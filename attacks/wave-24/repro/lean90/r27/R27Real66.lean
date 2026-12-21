import R27Plane65
import R27Sector65
import R27Tail65
import R27Line65

/-! The plane need not have a prime fibre at the selected integer. -/
noncomputable section
namespace R27Real66
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 Filter
open R27Sector65
open scoped Topology Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
variable {f : BinaryPolynomial} (Y : Seat59.Fixed f)

theorem splitTest (reg : Regular f) (hd : 0 < f.totalDegree) :
    Y.big ↔ PoleSupply Y ∧ GenericPair Y := by
  constructor
  · intro big
    constructor
    · obtain ⟨a,ha,H,n,h,t⟩ := Y.adj.pair big Y.genuine
      apply (poleCriterion Y hd).mp
      refine ⟨a,H,ha,n,?_⟩
      rw [sub_mul]
      have u := (Y.adj.W a).smul_mem (Y.r:ℚ) h
      rw [Algebra.smul_def,map_natCast] at u
      exact (Y.adj.W a).sub_mem t u
    by_contra bad
    have comp := composedOfRankOne Y hd bad
    obtain ⟨d,e,C,w⟩ := big
    have eq : d = 2 := by exact_mod_cast e.symm.trans Y.adj.dim
    subst d
    obtain ⟨j,g,gt⟩ := (w.and_eventually (eventually_gt_atTop (C*(2*Y.adj.D+1)))).exists
    rw [Y.adj.rank,pow_two] at g
    have pos : 0 < j := (Nat.zero_le _).trans_lt gt
    have le := (composedRank Y hd comp j).trans (Nat.add_le_add_right (Nat.div_le_self _ _) 1)
    have small : Module.finrank ℚ (Y.adj.W j) ≤ (2*Y.adj.D+1)*j := by
      rw [add_mul,one_mul,mul_assoc]
      exact le.trans (Nat.add_le_add_left pos _)
    have u := g.trans (Nat.mul_le_mul_left _ small)
    rw [← mul_assoc] at u
    exact (Nat.mul_lt_mul_of_pos_right gt pos).not_ge u
  rintro ⟨sup,pair⟩
  obtain ⟨a,H,ha,nh,k⟩ := (poleCriterion Y hd).mpr sup
  obtain ⟨b,P,Q,p,q,nq,ind⟩ := specialize Y hd pair
  exact fromSections Y.adj reg (.inl (crossOfRestriction Y.adj reg ha nh k p q nq ind))

theorem lowTest (reg : Regular f) (hd : 0 < f.totalDegree) :
    Low Y ↔ RigidPole Y ∨ Composed Y := by
  rw [lowIff,splitTest Y reg hd,rigidIff]
  exact ⟨fun h => or_iff_not_imp_left.mpr fun u =>
    composedOfRankOne Y hd (fun g => h ⟨not_not.mp u,g⟩),
    fun h s => h.elim (· s.1) fun c => rankOneOfComposed Y c s.2⟩

variable {T : Blowup60.Tower f} (z : Reached T)

def Joint : Prop :=
  ∃ (r : ℕ) (_ : ∀ i, r ∉ z.t.bad i) (h : f - r ≠ 0)
    (u : ∀ i, (Seat58.inc (f-r))⁻¹ ∈ (z.t.D.v i).R)
    (C : Seat59.Charts z.y.G z.t.D f r),
    let A : Seat59.Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
    PoleSupply A ∧ GenericPair A ∧ RealModels A

theorem common (reg : Regular f) (hd : 0 < f.totalDegree) :
    OnePower z ↔ Joint z := by
  constructor
  · rintro ⟨r,good,h,u,C,j,hj,large,real⟩
    let A : Seat59.Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
    have b := A.growth.mpr ⟨j,hj,atPower A large⟩
    exact ⟨r,good,h,u,C,((splitTest A reg hd).mp b).1,((splitTest A reg hd).mp b).2,real⟩
  rintro ⟨r,good,h,u,C,p,g,m⟩
  let A : Seat59.Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
  obtain ⟨j,hj,large⟩ := excess A ((splitTest A reg hd).mpr ⟨p,g⟩) 0
  exact ⟨r,good,h,u,C,j,hj,large,m⟩

/-- An unchanged plane over the same state suffices for transfer when the
level guard permits it. No new identification of the two log lines. -/
theorem transfer {A : Seat59.Fixed f} (same : A.G = Y.G)
    (level : Squarefree (f - (Y.r:BinaryPolynomial)) → A.r = Y.r)
    (models : RealModels A) : RealModels Y := by
  have move {p t} (s : Supply A p t) : Supply Y p t := by
    obtain ⟨X,F,⟨guard,π,hι,hπ⟩,localData⟩ := s
    refine ⟨X,F,⟨?_,?_⟩,localData⟩
    · intro sf
      exact (guard (by rw [level sf]; exact sf)).trans (level sf)
    rw [← same]
    exact ⟨π,hι,hπ⟩
  intro G hg
  obtain ⟨Q,hQ,a,b⟩ := models G hg
  exact ⟨Q,hQ,move a,fun B t r => move (b B t r)⟩

theorem eitherLevel :
    ((∀ h : z.fixed.big, Area58.LogFrame (z.fixed.surface h) → RealModels z.fixed) ∧
      (¬z.fixed.big → Low z.fixed → OnePower z)) ↔
    OnePower z ∧ (Squarefree (f - (z.fixed.r:BinaryPolynomial)) → z.fixed.big → RealModels z.fixed) := by
  constructor
  · rintro ⟨b,l⟩
    refine ⟨?_,fun _ h => b h (z.fixed.strip h)⟩
    by_cases h : z.fixed.big
    · obtain ⟨j,hj,m⟩ := excess z.fixed h 0
      exact ⟨z.fixed.r,z.t.resolved.choose.choose_spec.1,z.fixed.genuine,z.fixed.inv,
        z.fixed.C,j,hj,m,b h (z.fixed.strip h)⟩
    exact l h (ceiling z.fixed h)
  rintro ⟨power,s⟩
  refine ⟨fun h _ => ?_,fun _ _ => power⟩
  by_cases sf : Squarefree (f - (z.fixed.r:BinaryPolynomial))
  · exact s sf h
  obtain ⟨r,_,g,u,C,_,_,_,a⟩ := power
  exact transfer z.fixed (A := ⟨z.y.G,z.t.D,r,g,u,C⟩) rfl (fun v => (sf v).elim) a

end R27Real66
end

noncomputable section
namespace R27Real66
open Area58 R27Plane65 Row27 Filter
open scoped Topology Classical
open PolynomialValues.Arithmetic.Deduction.BinaryValues
set_option maxHeartbeats 2300000

/-- Elementary chart words. All equations on the output will be germ equations on
the full complement of the indicated axes, not just on the sample. -/
def elementary (g : XY → XY) (k : ℝ) : Prop :=
  k ≠ 0 ∧ ∃ (b : XY → XY) (d : XY → Der),
    ∀ x, b (g x) = x ∧ HasFDerivAt g (d x) x ∧ (d x).det = k

def mat (a b c d : ℝ) : Der :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
theorem matDet (a b c d : ℝ) : (mat a b c d).det = a*d-b*c := by
  change LinearMap.det (mat a b c d).toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,mat]

theorem eid : elementary id 1 := by
  refine ⟨one_ne_zero,id,fun _ => ContinuousLinearMap.id ℝ XY,fun x => ⟨rfl,hasFDerivAt_id _,?_⟩⟩
  exact LinearMap.det_id

theorem ecomp {u v : XY → XY} {k l : ℝ} (a : elementary u k) (b : elementary v l) :
    elementary (v ∘ u) (l*k) := by
  obtain ⟨nk,s,d,h⟩ := a
  obtain ⟨nl,t,e,g⟩ := b
  refine ⟨mul_ne_zero nl nk,s ∘ t,fun x => (e (u x)).comp (d x),fun x => ?_⟩
  refine ⟨by simp only [Function.comp_apply,(g _).1,(h _).1],(g _).2.1.comp x (h x).2.1,?_⟩
  exact (LinearMap.det_comp (e (u x)).toLinearMap (d x).toLinearMap).trans
    (congrArg₂ (· * ·) (g _).2.2 (h x).2.2)

theorem eswap : elementary Prod.swap (-1) := by
  refine ⟨by norm_num,Prod.swap,fun _ => mat 0 1 1 0,fun x => ⟨rfl,?_,by norm_num [matDet]⟩⟩
  have e : (Prod.swap : XY → XY) = (mat 0 1 1 0 : XY → XY) := by ext <;> simp [mat]
  rw [e]
  exact (mat _ _ _ _).hasFDerivAt

theorem eshear (c : ℝ) (n : ℕ) : elementary (fun p => (p.1-c*p.2^n,p.2)) 1 := by
  let l := ContinuousLinearMap.fst ℝ ℝ ℝ
  let r := ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨one_ne_zero,fun p => (p.1+c*p.2^n,p.2),
    fun x => mat 1 (-(c*(n*x.2^(n-1)))) 0 1,fun x => ⟨by simp,?_,by simp [matDet]⟩⟩
  have hd := (l.hasFDerivAt (x := x)).sub
    (((hasDerivAt_pow n x.2).comp_hasFDerivAt x r.hasFDerivAt).const_mul c)
  have e : mat 1 (-(c*(n*x.2^(n-1)))) 0 1 = (l - c • (n*x.2^(n-1)) • r).prod r := by
    ext <;> simp [l,r,mat]
  dsimp only
  rw [e]
  exact hd.prodMk r.hasFDerivAt

theorem epair (B : PairData) : elementary (pair B) (B.c-B.c') := by
  refine ⟨sub_ne_zero.mpr B.ne,undo B,fun _ => mat 1 (-B.c) 1 (-B.c'),
    fun x => ⟨left B x,?_,by rw [matDet]; ring⟩⟩
  have e : pair B = fun q => mat 1 (-B.c) 1 (-B.c') q - (B.r,B.t) := by
    ext <;> simp [mat,pair] <;> ring
  rw [e]
  exact (mat _ _ _ _).hasFDerivAt.sub_const _

/-- Track the original plane, a rational polynomial presentation and the
Jacobian simultaneously. The final sign is allowed to depend on the lattice. -/
theorem coordinates (G : Lattice) (hg : reach G) :
    ∃ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 ∧
      elementary (fun x => (plain A x,plain B x)) k ∧
      ∀ z, (plain A (start.p z),plain B (start.p z)) = G.p z := by
  let P := fun W : Lattice => ∃ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 ∧
      elementary (fun x => (plain A x,plain B x)) k ∧
      ∀ z, (plain A (start.p z),plain B (start.p z)) = W.p z
  have first : P start := by
    refine ⟨MvPolynomial.X 0,MvPolynomial.X 1,1,abs_one,?_,?_⟩
    · simp [plain,Faces59.readAt,liftRat]
      exact eid
    intro z
    simp [plain,Faces59.readAt,liftRat]
  have swap (W) (h : P W) : P W.swap := by
    obtain ⟨A,B,k,n,e,r⟩ := h
    exact ⟨B,A,-1*k,by simp [n],ecomp e eswap,fun z => congrArg Prod.swap (r z)⟩
  refine hg P first (swap _ first) ?_
  intro W h c n b d
  have move : P (W.move c n) := by
    obtain ⟨A,B,k,a,e,r⟩ := h
    let U := A - MvPolynomial.C c * B^n
    have iden (x) : plain U x = plain A x - c * plain B x ^ n := by
      simp [plain,U,Faces59.readAt,liftRat]
    refine ⟨U,B,1*k,by simpa using a,?_,?_⟩
    · simp only [iden]
      exact ecomp e (eshear c n)
    intro z
    rw [iden]
    exact congrArg (Shears57.shear c n) (r z)
  unfold step
  split
  · exact swap _ move
  exact move

theorem globalReading {f Q : BinaryPolynomial} {G : Lattice} (rep : Faces59.Represents f G Q)
    (A B : BinaryPolynomial) (r : ∀ z, (plain A (start.p z),plain B (start.p z)) = G.p z)
    (x : XY) : plain Q (plain A x,plain B x) = plain f x := by
  have eq : liftRat (Faces59.pull Q A B) = liftRat f := by
    apply mesh start
    intro z
    change Faces59.readAt (Faces59.pull Q A B) _ _ = Faces59.readAt f _ _
    rw [Faces59.pull_read]
    change plain Q (plain A (start.p z),plain B (start.p z)) = _
    rw [r]
    exact (rep z).trans (lifted_value f z).symm
  have e := Faces59.pull_read Q A B x.1 x.2
  unfold Faces59.readAt at e
  rw [eq] at e
  exact e.symm

end R27Real66
end

noncomputable section
namespace R27Real66
open Area58 R27Plane65 Row27 Filter
open scoped Topology Classical
set_option maxHeartbeats 2500000
variable {I : Axes} {w : XY} {x y : XY → ℝ}

theorem live (h : AxisUnit I w x) : ∀ᶠ t in 𝓝 w, I.ok t → x t ≠ 0 := by
  obtain ⟨u,m,n,c,a,e⟩ := h
  filter_upwards [e,c.eventually_ne a] with t h b ok
  rw [h ok]
  exact mul_ne_zero (mul_ne_zero b (zpow_ne_zero _ ok.1)) (zpow_ne_zero _ ok.2)

theorem constant {c : ℝ} (nz : c ≠ 0) : AxisUnit I w (fun _ => c) :=
  ⟨_,0,0,continuousAt_const,nz,Eventually.of_forall fun _ _ => by simp⟩

theorem times (a : AxisUnit I w x) (b : AxisUnit I w y) :
    AxisUnit I w (fun t => x t * y t) := by
  obtain ⟨u,m,n,c,d,e⟩ := a
  obtain ⟨v,k,l,h,i,j⟩ := b
  refine ⟨fun t => u t * v t,m+k,n+l,c.mul h,mul_ne_zero d i,?_⟩
  filter_upwards [e,j] with t r s ok
  rw [r ok,s ok,zpow_add₀ ok.1,zpow_add₀ ok.2]
  ring

theorem invert (a : AxisUnit I w x) : AxisUnit I w (fun t => (x t)⁻¹) := by
  obtain ⟨u,m,n,c,d,e⟩ := a
  refine ⟨fun t => (u t)⁻¹,-m,-n,c.inv₀ d,inv_ne_zero d,?_⟩
  filter_upwards [e] with t r ok
  rw [r ok,zpow_neg,zpow_neg,mul_inv,mul_inv]

/-- The polynomial identity clearing a pole need only hold off the boundary. -/
def Cleared (I : Axes) (w : XY) (F : XY → ℝ) : Prop :=
  (∃ u, ContinuousAt u w ∧ ∀ᶠ t in 𝓝 w, I.ok t → F t = u t) ∨
  ∃ (m n : ℕ) (u : XY → ℝ), ContinuousAt u w ∧ u w ≠ 0 ∧
    ∀ᶠ t in 𝓝 w, I.ok t → F t * (I.a t).1^m * (I.a t).2^n = u t

theorem readable {F} (h : Cleared I w F) : Readable I w F := by
  rcases h with c|⟨m,n,u,c,d,e⟩
  · exact .inl c
  right
  refine ⟨u,-(m:ℤ),-(n:ℤ),c,d,?_⟩
  filter_upwards [e] with t r ok
  rw [← r ok,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast]
  have h1 := ok.1
  have h2 := ok.2
  field_simp

def turn (x : XY) : XY := (x.1⁻¹,x.2)
def blow (x : XY) : XY := (x.1,x.1*x.2)
def turnJ (t : ℝ) := -(t⁻¹*t⁻¹)

inductive Word (I : Axes) (w : XY) : (XY → XY) → (XY → ℝ) → Prop where
  | base : Word I w id (fun _ => 1)
  | post {g J u k} : Word I w g J → elementary u k → Word I w (u ∘ g) (fun t => k*J t)
  | inv {g J} : Word I w g J → AxisUnit I w (fun t => (g t).1) →
      Word I w (turn ∘ g) (fun t => turnJ (g t).1 * J t)
  | exc {g J} : Word I w g J → AxisUnit I w (fun t => (g t).1) →
      Word I w (blow ∘ g) (fun t => (g t).1 * J t)

def Sound (I : Axes) (w : XY) (g : XY → XY) (J : XY → ℝ) : Prop :=
  AxisUnit I w J ∧ ∃ (b : XY → XY) (d : XY → Der),
    (∀ t, (d t).det = J t) ∧
    ∀ᶠ t in 𝓝 w, I.ok t → b (g t) = t ∧ HasFDerivAt g (d t) t

theorem compose {g J} (h : Sound I w g J) (u v : XY → XY) (e : XY → Der) (k : XY → ℝ)
    (det : ∀ x, (e x).det = k x)
    (unit : AxisUnit I w (k ∘ g))
    (reg : ∀ᶠ t in 𝓝 w, I.ok t → v (u (g t)) = g t ∧ HasFDerivAt u (e (g t)) (g t)) :
    Sound I w (u ∘ g) (fun t => k (g t)*J t) := by
  obtain ⟨a,b,d,r,s⟩ := h
  refine ⟨times unit a,b ∘ v,fun t => (e (g t)).comp (d t),fun t => ?_,?_⟩
  · exact (LinearMap.det_comp (e (g t)).toLinearMap (d t).toLinearMap).trans
      (congrArg₂ (· * ·) (det _) (r _))
  filter_upwards [reg,s] with t he hd ok
  exact ⟨(congrArg b (he ok).1).trans (hd ok).1,(he ok).2.comp t (hd ok).2⟩

theorem turnD (p : XY) (a : p.1 ≠ 0) :
    HasFDerivAt turn (mat (turnJ p.1) 0 0 1) p := by
  let l := ContinuousLinearMap.fst ℝ ℝ ℝ
  let r := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h := (hasDerivAt_inv a).comp_hasFDerivAt p l.hasFDerivAt
  have eq : mat (turnJ p.1) 0 0 1 = (-(p.1^2)⁻¹ • l).prod r := by
    ext <;> simp [mat,l,r,turnJ,pow_two]
  rw [eq]
  exact h.prodMk r.hasFDerivAt

theorem blowD (p : XY) : HasFDerivAt blow (mat 1 0 p.2 p.1) p := by
  let l := ContinuousLinearMap.fst ℝ ℝ ℝ
  let r := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h := (l.hasFDerivAt (x := p)).mul r.hasFDerivAt
  have eq : mat 1 0 p.2 p.1 = l.prod (p.1 • r + p.2 • l) := by
    ext <;> simp [mat,l,r,add_comm]
  rw [eq]
  exact l.hasFDerivAt.prodMk h

theorem sound {g J} (h : Word I w g J) : Sound I w g J := by
  induction h with
  | base => exact ⟨constant one_ne_zero,id,fun _ => ContinuousLinearMap.id ℝ XY,
      fun _ => LinearMap.det_id,Eventually.of_forall fun t _ => ⟨rfl,hasFDerivAt_id t⟩⟩
  | @post g J u k _ a ih =>
      obtain ⟨nz,b,d,e⟩ := a
      exact compose ih u b d (fun _ => k) (fun x => (e x).2.2) (constant nz)
        (Eventually.of_forall fun t _ => ⟨(e _).1,(e _).2.1⟩)
  | @inv g J _ a ih =>
      apply compose ih turn turn (fun x => mat (turnJ x.1) 0 0 1) (fun x => turnJ x.1)
        (by intro x; simp [matDet])
      · have m := times (constant (I := I) (w := w) (neg_ne_zero.mpr (one_ne_zero : (1:ℝ) ≠ 0)))
          (times (invert a) (invert a))
        simpa [turnJ,Function.comp_def] using m
      filter_upwards [live a] with t e ok
      exact ⟨by simp [turn],turnD _ (e ok)⟩
  | @exc g J _ a ih =>
      apply compose ih blow (fun x => (x.1,x.2/x.1)) (fun x => mat 1 0 x.2 x.1)
        Prod.fst (by intro x; simp [matDet]) a
      filter_upwards [live a] with t e ok
      exact ⟨by simp [blow,mul_div_cancel_left₀ _ (e ok)],blowD _⟩
end R27Real66
end

noncomputable section
namespace R27Real66
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 Area58 R27Plane65 Row27 Seat56 Filter
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin
open scoped Topology Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
local instance : NumberField ground := ⟨⟩
variable {f : BinaryPolynomial} {s : Surface f}

theorem singlePlace (F : LogFrame s) (v : InfinitePlace ground) (z : Plane) :
    F.normAt z = F.met.scale (spMap v.embedding ≫ (s.pt z).val) * ‖v.embedding (F.a z)‖ := by
  have same (u : InfinitePlace ground) : u.embedding = v.embedding := by
    let e := (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).symm.toAlgHom.toRingHom
    have eq := RingHom.ext_rat (u.embedding.comp e) (v.embedding.comp e)
    apply RingHom.ext
    intro x
    obtain ⟨r,hr⟩ := (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).symm.surjective x
    subst x
    exact DFunLike.congr_fun eq r
  have sum : (∑ u : InfinitePlace ground, (u.mult:ℝ)) = 1 := by
    rw [← Nat.cast_sum,InfinitePlace.sum_mult_eq,degreeOne,Nat.cast_one]
  unfold LogFrame.normAt
  rw [Finset.sum_congr rfl (fun u _ => congrArg
    (fun i : ground →+* ℂ => (u.mult:ℝ) *
      Real.log (F.met.scale (spMap i ≫ (s.pt z).val) * ‖i (F.a z)‖)) (same u)),
    ← Finset.sum_mul,sum,one_mul,Real.exp_log]
  exact mul_pos (F.met.pos _) (norm_pos_iff.mpr ((map_ne_zero _).mpr (F.nz _)))

local instance ringTopology (A : Type) [CommRing A] : TopologicalSpace (A →+* ℂ) :=
  .induced (fun q => (q : A → ℂ)) inferInstance

abbrev Piece (s : Surface f) := Seat58.Patch s.π s.L
abbrev Boxes (s : Surface f) := Seat58.Archimedean s.π s.L
abbrev Space (A : Boxes s) := Σ i, ↥(A.P i).K
def atPoint (s : Surface f) (v : InfinitePlace ground) (z : Plane) :=
  spMap v.embedding ≫ (s.pt z).val

theorem compactBoxes (s : Surface f) :
    ∃ A : Boxes s, CompactSpace (Space A) ∧
      ∀ p : sp ℂ ⟶ s.X, ∃ i, ∃ q ∈ (A.P i).K, spMap q ≫ (A.P i).i = p := by
  have := s.proper
  obtain ⟨B,_⟩ := Frames.localFrames s.L s.line
  obtain ⟨P,h⟩ := R27Tail65.Compact.patches s.π B
  let _ : ∀ i, CompactSpace ↥(P.P i).K := fun i => isCompact_iff_compactSpace.mp (P.P i).compact
  exact ⟨P,inferInstance,h⟩

def frameValue (F : LogFrame s) (P : Piece s) (q : P.R →+* ℂ) :=
  OAI.NumberTheory.Vojta.value F.b P.s (spMap q ≫ P.i) (P.inside _)
def normFrame (F : LogFrame s) (P : Piece s) (q : P.R →+* ℂ) :=
  F.met.scale (spMap q ≫ P.i) * ‖frameValue F P q‖

theorem normContinuous (F : LogFrame s) (P : Piece s) :
    Continuous (normFrame F P) := by
  have h : ContinuousOn (normFrame F P) Set.univ :=
    (F.met.continuous P.U P.s P.frame P.R P.i P.inside P.σ).mono
      (fun _ _ => R27Tail65.Compact.unique _ _)
  exact continuousOn_univ.mp h

def volume (I : Axes) (J : XY → ℝ) (t : XY) := J t * ((I.a t).1 * (I.a t).2)

/-- A local coefficient of the log two-form, before application of a metric.
The identity is multiplicative, including at a zero of the level difference. -/
def Coeff (F : LogFrame s) (P : Piece s) (v : InfinitePlace ground)
    (I : Axes) (J : XY → ℝ) (z : Plane) (q : P.R →+* ℂ) (t : XY) (a : ℂ) : Prop :=
  ((level f z - s.r : ℝ) : ℂ) * v.embedding (F.a z) =
    (volume I J t : ℂ) * a * frameValue F P q

theorem density (F : LogFrame s) (P : Piece s) (v : InfinitePlace ground)
    {I : Axes} {J : XY → ℝ} {z : Plane} {q : P.R →+* ℂ} {t : XY} {a : ℂ}
    (e : spMap q ≫ P.i = atPoint s v z) (eq : Coeff F P v I J z q t a) :
    weight F z = |volume I J t| * (‖a‖ * normFrame F P q) := by
  have h := congrArg norm eq
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
  rw [weight,singlePlace F v,normFrame,e]
  unfold atPoint
  rw [mul_left_comm,h]
  ring

end R27Real66
end

noncomputable section
namespace R27Real66
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 Area58 R27Plane65 Row27 Seat56 Filter EndCharts64
open R27Tail65
attribute [local instance] ringTopology
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane
open scoped Topology Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
local instance : NumberField ground := ⟨⟩
variable {f : BinaryPolynomial} {s : Surface f} {Y : Seat59.Fixed f}

theorem affineControl {S : Scheme.{0}} {R : Type} [CommRing R] (g : sp R ⟶ S)
    [IsOpenImmersion g] {V : S.Opens} (t : Γ(S,V)) (p : R →+* ℂ)
    (e : supp (spMap p ≫ g) ∈ V) :
    ∃ v : (R →+* ℂ) → ℂ, ContinuousAt v p ∧
      ∀ᶠ q in 𝓝 p, ∀ h : supp (spMap q ≫ g) ∈ V,
        Compact.atField (spMap q ≫ g) (atO V _ h t) = v q := by
  have a : IsAffineOpen (Affine.U g) := (isAffineOpen_top _).image_of_isOpenImmersion g
  obtain ⟨d,k,hd⟩ := a.exists_basicOpen_le (V := V) ⟨_,e⟩ ⟨_,trivial,rfl⟩
  obtain ⟨m,hm⟩ := clearOn a d (res k t)
  obtain ⟨c,hc,_⟩ := hm m le_rfl
  let C := (Affine.sec g).symm c
  let D := (Affine.sec g).symm d
  have nz : p D ≠ 0 := (Compact.principal g d _).mp hd
  have cont (b : R) : Continuous (fun q : R →+* ℂ => q b) :=
    (continuous_apply b).comp (continuous_induced_dom (f := fun q : R →+* ℂ => (q : R → ℂ)))
  refine ⟨fun q => q C / q D ^ m,(cont C).continuousAt.div
    ((cont D).pow _).continuousAt (pow_ne_zero _ nz),?_⟩
  filter_upwards [(cont D).continuousAt.eventually_ne nz] with q nq hv
  have h := (Compact.principal g d q).mpr nq
  apply (eq_div_iff (pow_ne_zero _ nq)).mpr
  unfold C D
  rw [← Compact.evaluate g c q (S.basicOpen_le d h),hc _ h,map_mul,map_pow,at_res,
    Compact.evaluate,mul_comm]

theorem pushValue {S X : Scheme.{0}} (p : sp ℂ ⟶ S) (a : S ⟶ X)
    {V : X.Opens} (t : Γ(X,V)) (h : supp (p ≫ a) ∈ V) :
    Compact.atField p (atO _ _ (show supp p ∈ a ⁻¹ᵁ V from h) ((a.app V).hom t)) =
      Compact.atField (p ≫ a) (atO V _ h t) := by
  have hp : supp p ∈ a ⁻¹ᵁ V := h
  have e : a.app V ≫ S.presheaf.germ _ _ hp ≫ Scheme.stalkClosedPointTo p =
      X.presheaf.germ _ _ h ≫ Scheme.stalkClosedPointTo (p ≫ a) := by
    rw [valueTop p hp,valueTop (p ≫ a) h,← Category.assoc]
    exact congrArg (· ≫ (Scheme.ΓSpecIso (.of ℂ)).hom)
      ((congrArg (· ≫ p.appLE _ _ (allOver p hp)) (Scheme.Hom.appLE_eq_app a).symm).trans
        (Scheme.Hom.appLE_comp_appLE p a V (a ⁻¹ᵁ V) ⊤ le_rfl (allOver p hp)))
  exact ConcreteCategory.congr_hom e t

def Over (P : Piece s) (v : InfinitePlace ground) (q : P.R →+* ℂ) (z : Plane) : Prop :=
  spMap q ≫ P.i = atPoint s v z

theorem readNear (a : s.X ⟶ Y.G.X) (ha : s.ι ≫ a = Y.G.base.ι)
    (P : Piece s) (v : InfinitePlace ground) (q : P.R →+* ℂ)
    (hq : supp ((spMap q ≫ P.i) ≫ a) ∈ Affine.U Y.G.base.ι) (Q : BinaryPolynomial) :
    ∃ u : (P.R →+* ℂ) → ℝ, ContinuousAt u q ∧
      ∀ᶠ y in 𝓝 q, ∀ z, Over P v y z → (integerEvaluation Q z : ℝ) = u y := by
  let t := Affine.sec Y.G.base.ι Q
  obtain ⟨l,c,h⟩ := affineControl P.i ((a.app _).hom t) q hq
  refine ⟨fun y => (l y).re,Complex.continuous_re.continuousAt.comp c,?_⟩
  filter_upwards [h] with y hy z eq
  let u := (v.embedding.comp (algebraMap ℚ ground)).comp (evalZ z)
  have lift : (spMap y ≫ P.i) ≫ a = spMap u ≫ Y.G.base.ι := by
    rw [show spMap y ≫ P.i = _ from eq]
    change (spMap v.embedding ≫ (spMap ((algebraMap ℚ ground).comp (evalZ z)) ≫ s.ι)) ≫ a = _
    erw [Category.assoc,Category.assoc,ha,← Category.assoc]
    unfold spMap
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    rfl
  have mem : supp ((spMap y ≫ P.i) ≫ a) ∈ Affine.U Y.G.base.ι := by
    rw [lift]
    exact ⟨_,trivial,rfl⟩
  have aux (x : sp ℂ ⟶ Y.G.X) (e : x = spMap u ≫ Y.G.base.ι)
      (m : supp x ∈ Affine.U Y.G.base.ι) :
      Compact.atField x (atO _ _ m t) = u Q := by
    subst x
    exact (Compact.evaluate Y.G.base.ι t u m).trans (congrArg u
      ((Affine.sec Y.G.base.ι).symm_apply_apply Q))
  have e₀ : l y = u Q := (hy mem).symm.trans ((pushValue _ a t mem).trans (aux _ lift mem))
  rw [e₀]
  have e := RingHom.ext_rat (v.embedding.comp (algebraMap ℚ ground)) (Rat.castHom ℂ)
  unfold u
  rw [RingHom.comp_apply,e]
  change (integerEvaluation Q z : ℝ) = ((integerEvaluation Q z : ℂ)).re
  simp

theorem uniqueInteger {x : ℝ} {i j : ℤ}
    (p : |(i:ℝ)-x| < 1/2) (q : |(j:ℝ)-x| < 1/2) : i = j := by
  rw [abs_lt] at p q
  have a : i < j+1 := by exact_mod_cast (show (i:ℝ) < (j:ℝ)+1 by linarith)
  have b : j < i+1 := by exact_mod_cast (show (j:ℝ) < (i:ℝ)+1 by linarith)
  omega

theorem finiteCentre (a : s.X ⟶ Y.G.X) (ha : s.ι ≫ a = Y.G.base.ι)
    (P : Piece s) (v : InfinitePlace ground) (q : P.R →+* ℂ)
    (hq : supp ((spMap q ≫ P.i) ≫ a) ∈ Affine.U Y.G.base.ι) :
    ∃ z₀ : Plane, ∀ᶠ y in 𝓝 q, ∀ z, Over P v y z → z = z₀ := by
  obtain ⟨x,c,hx⟩ := readNear a ha P v q hq (MvPolynomial.X 0)
  obtain ⟨y,d,hy⟩ := readNear a ha P v q hq (MvPolynomial.X 1)
  let B (z : Plane) := |(z.1:ℝ)-x q| < 1/2 ∧ |(z.2:ℝ)-y q| < 1/2
  have near : ∀ᶠ w in 𝓝 q, ∀ z, Over P v w z → B z := by
    filter_upwards [hx,hy,c.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2)),
      d.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2))] with w u r i j z e
    rw [Real.dist_eq,← u z e] at i
    rw [Real.dist_eq,← r z e] at j
    simpa [integerEvaluation,PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation,B] using And.intro i j
  by_cases b : ∃ z, B z
  · obtain ⟨z,h⟩ := b
    exact ⟨z,near.mono fun _ hw k e =>
      Prod.ext (uniqueInteger (hw k e).1 h.1) (uniqueInteger (hw k e).2 h.2)⟩
  exact ⟨0,near.mono fun _ hw k e => (b ⟨k,hw k e⟩).elim⟩

end R27Real66
end

noncomputable section
namespace R27Real66
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 Row27 Seat56 Filter
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
open scoped Topology Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000
local instance : NumberField ground := ⟨⟩
variable {f : BinaryPolynomial} {s : Surface f} {Y : Seat59.Fixed f}
variable {p : Plane → XY} {W : Plane → ℝ} {T : Tests}

theorem window {I : Axes} {w : XY} {g J} {ρ : XY → ℝ}
    (word : Word I w g J) (dens : ContinuousAt ρ w)
    (reads : ∀ i, Cleared I w (T i ∘ g)) (x : Plane → XY) :
    ∃ B : Window p W T, B.w = w ∧ B.point = x ∧
      ∀ z, I.ok (x z) → g (x z) = p z → W z = |volume I J (x z)| * ρ (x z) → B.good z := by
  obtain ⟨unit,b,d,det,ok⟩ := sound word
  have inv : ∀ᶠ t in 𝓝 w, I.ok t → b (g t) = t ∧ HasFDerivAt g (d t) t ∧ (d t).det ≠ 0 := by
    filter_upwards [ok,live unit] with t h k m
    exact ⟨(h m).1,(h m).2,(det t).symm ▸ k m⟩
  refine ⟨⟨I,w,g,b,d,ρ,dens,inv,by simp only [det]; exact unit,
    fun i => readable (reads i),x⟩,rfl,rfl,fun z u h j => ⟨u,h,?_⟩⟩
  dsimp only
  rw [det]
  exact j

theorem singleton (p : Plane → XY) (W : Plane → ℝ) (T : Tests)
    (cts : ∀ i, Continuous (T i)) (k : Plane) :
    ∃ B : Window p W T, B.good k ∧ B.point k = B.w := by
  let I : Axes := ⟨false,false⟩
  obtain ⟨B,hw,hp,h⟩ := window (p := p) (W := W) (T := T) (I := I) (w := p k)
    .base (ρ := fun _ => W k) continuousAt_const
    (fun i => Or.inl ⟨T i,(cts i).continuousAt,Eventually.of_forall fun _ _ => rfl⟩) p
  exact ⟨B,h k ⟨one_ne_zero,one_ne_zero⟩ rfl (by simp [I,volume,Axes.a,ax]),
    by rw [hw,hp]⟩

/-- Remaining local equations on one *actual* affine box. No derivative,
inverse, norm, compactness, limiting ratio or patch inequality is a field. -/
def BoundaryWord (F : LogFrame s) (p : Plane → XY) (T : Tests)
    (P : Piece s) (v : InfinitePlace ground) (q : P.R →+* ℂ) : Prop :=
  ∃ (I : Axes) (w : XY) (g : XY → XY) (J : XY → ℝ)
    (u : (P.R →+* ℂ) → XY) (ξ : XY → (P.R →+* ℂ)) (c : XY → ℂ),
    Word I w g J ∧ (∀ i, Cleared I w (T i ∘ g)) ∧
    ContinuousAt u q ∧ u q = w ∧ ContinuousAt ξ w ∧ ContinuousAt c w ∧
    ∀ᶠ y in 𝓝 q, ∀ z, Over P v y z →
      I.ok (u y) ∧ g (u y) = p z ∧ ξ (u y) = y ∧ Coeff F P v I J z y (u y) (c (u y))

theorem onBox (F : LogFrame s) (P : Piece s) (v : InfinitePlace ground)
    (q : P.R →+* ℂ) (w : BoundaryWord F p T P v q) :
    ∃ (B : Window p (weight F) T) (u : (P.R →+* ℂ) → XY), ContinuousAt u q ∧ u q = B.w ∧
      ∀ᶠ y in 𝓝 q, ∀ z, Over P v y z → B.good z ∧ B.point z = u y := by
  obtain ⟨I,t,g,J,u,ξ,c,word,reads,cu,e,cξ,cc,h⟩ := w
  let ρ (x : XY) := ‖c x‖ * normFrame F P (ξ x)
  have cont : ContinuousAt ρ t := cc.norm.mul ((normContinuous F P).continuousAt.comp cξ)
  let rel (z : Plane) (y : P.R →+* ℂ) := Over P v y z
  have unique {z y r} (hy : rel z y) (hr : rel z r) : y = r := by
    have eq := (cancel_mono P.i).mp (show spMap y ≫ P.i = spMap r ≫ P.i from
      Eq.trans hy (Eq.symm hr))
    exact congrArg CommRingCat.Hom.hom (congrArg Quiver.Hom.unop (Scheme.Spec.map_injective eq))
  let x (z : Plane) := if a : ∃ y, rel z y then u a.choose else 0
  obtain ⟨B,hw,hx,good⟩ := window (p := p) (W := weight F) word cont reads x
  refine ⟨B,u,cu,e.trans hw.symm,?_⟩
  filter_upwards [h] with y hy z ez
  obtain ⟨a,b,d,k⟩ := hy z ez
  have ee : ∃ y, rel z y := ⟨y,ez⟩
  have r : x z = u y := by unfold x; rw [dite_eq_left ee,unique ee.choose_spec ez]
  refine ⟨good z (r.symm ▸ a) (by rw [r]; exact b) ?_,by rw [hx,r]⟩
  unfold ρ; rw [r,d]
  exact density F P v ez k

/-- Only points over infinity that are approached by more than one
integer sample may require a word. The index is the chosen box of the
compact cover of all complex points of this particular surface. -/
def Boundary (F : LogFrame s) (a : s.X ⟶ Y.G.X) (p : Plane → XY) (T : Tests) : Prop :=
  ∀ (A : Boxes s) (v : InfinitePlace ground) (i : A.I) (q : (A.P i).R →+* ℂ),
    q ∈ (A.P i).K → supp ((spMap q ≫ (A.P i).i) ≫ a) ∉ R27Tail65.Affine.U Y.G.base.ι →
    (∀ z₀, ∃ᶠ y in 𝓝 q, ∃ z, Over (A.P i) v y z ∧ z ≠ z₀) →
      BoundaryWord F p T (A.P i) v q

theorem atlas (F : LogFrame s) (a : s.X ⟶ Y.G.X) (ha : s.ι ≫ a = Y.G.base.ι)
    (cts : ∀ i, Continuous (T i)) (data : Boundary F a p T) :
    Atlas p (weight F) T := by
  obtain ⟨A,comp,cover⟩ := compactBoxes s
  have n : Nonempty (InfinitePlace ground) := by
    by_contra! h
    have e : (∑ u : InfinitePlace ground, u.mult) = Module.finrank ℚ ground := InfinitePlace.sum_mult_eq
    rw [degreeOne,Finset.sum_of_isEmpty] at e
    contradiction
  let v := Classical.choice n
  have lifts (z : Plane) : ∃ x : Space A, Over (A.P x.1) v x.2.val z := by
    obtain ⟨i,r,m,e⟩ := cover (atPoint s v z)
    exact ⟨⟨i,r,m⟩,e⟩
  choose l hl using lifts
  refine ⟨Space A,inferInstance,comp,l,?_⟩
  rintro ⟨i,q⟩
  let P := A.P i
  have localBox : ∃ (B : Window p (weight F) T) (u : (P.R →+* ℂ) → XY),
      ContinuousAt u q.val ∧ u q.val = B.w ∧
      ∀ᶠ y in 𝓝 q.val, ∀ z, Over P v y z → B.good z ∧ B.point z = u y := by
    by_cases h : ∃ z₀, ∀ᶠ y in 𝓝 q.val, ∀ z, Over P v y z → z = z₀
    · obtain ⟨k,h⟩ := h
      obtain ⟨B,b,e⟩ := singleton p (weight F) T cts k
      refine ⟨B,fun _ => B.w,continuousAt_const,rfl,?_⟩
      filter_upwards [h] with y hy z hz
      rw [hy z hz]
      exact ⟨b,e⟩
    apply onBox F P v
    apply data A v i q.val q.property
    · exact fun mem => h (finiteCentre a ha P v _ mem)
    intro k nk
    exact h ⟨k,nk.mono fun y hy z hz => by_contra fun ne => hy ⟨z,hz,ne⟩⟩
  obtain ⟨B,u,c,e,h⟩ := localBox
  let j : ↥P.K → Space A := fun x => ⟨i,x⟩
  let r := Function.extend j (fun t => u t.val) (fun _ => (0 : XY))
  have hj (t) : r (j t) = u t.val := (show Function.Injective j from sigma_mk_injective (β := fun k => ↥(A.P k).K) (i := i)).extend_apply _ _ t
  have m : map j (𝓝 q) = 𝓝 (j q) := (Topology.IsOpenEmbedding.sigmaMk (σ := fun k => ↥(A.P k).K) (i := i)).map_nhds_eq q
  refine ⟨B,r,?_,(hj q).trans e,?_⟩
  · change Tendsto r (𝓝 (j q)) (𝓝 (r (j q)))
    rw [← m,hj,tendsto_map'_iff,show r ∘ j = u ∘ Subtype.val from funext hj]
    exact c.tendsto.comp continuousAt_subtype_val
  change ∀ᶠ t in 𝓝 (j q), ∀ k, l k = t → _
  rw [← m,eventually_map]
  filter_upwards [continuousAt_subtype_val.eventually h] with t ht k ek
  have hk := hl k
  rw [ek] at hk
  rw [hj]
  exact ht k hk

end R27Real66
end

noncomputable section
namespace R27Real66
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 Row27 Seat56 Filter
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
open scoped Topology Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
local instance : NumberField ground := ⟨⟩
variable {f : BinaryPolynomial} {s : Surface f} {Y : Seat59.Fixed f}

def Resolution (Y : Seat59.Fixed f) (T : Tests) : Prop :=
  ∃ (s : Surface f) (F : LogFrame s) (a : s.X ⟶ Y.G.X),
    (Squarefree (f - (Y.r:BinaryPolynomial)) → s.r = Y.r) ∧
    s.ι ≫ a = Y.G.base.ι ∧ a ≫ Y.G.π = s.π ∧ Boundary F a start.p T

theorem onSelected (b : Y.big) (F : LogFrame (Y.surface b)) (T : Tests)
    (h : Boundary (Y := Y) F (𝟙 Y.G.X) start.p T) : Resolution Y T :=
  ⟨Y.surface b,F,𝟙 Y.G.X,fun _ => rfl,Category.comp_id _,Category.id_comp _,h⟩

/-- A constant determinant change after the last exceptional chart. In
particular a possibly negative conjugate determinant divides the coefficient. -/
theorem post {p : Plane → XY} {k : ℝ} {u : XY → XY} {S T : Tests}
    (F : LogFrame s) (a : s.X ⟶ Y.G.X) (e : elementary u k)
    (eq : ∀ i x, T i (u x) = S i x) (data : Boundary F a p S) :
    Boundary F a (u ∘ p) T := by
  intro A v i q hq out lim
  obtain ⟨I,w,g,J,t,ξ,c,word,reads,cu,et,cξ,cc,h⟩ := data A v i q hq out lim
  refine ⟨I,w,u ∘ g,fun x => k*J x,t,ξ,fun x => c x / k,.post word e,?_,
    cu,et,cξ,cc.div_const _,?_⟩
  · intro j
    rw [show T j ∘ (u ∘ g) = S j ∘ g from funext fun x => eq j (g x)]
    exact reads j
  filter_upwards [h] with y hy z ez
  obtain ⟨b,r,d,o⟩ := hy z ez
  refine ⟨b,congrArg u r,d,?_⟩
  unfold Coeff at o ⊢
  rw [o]
  have ne : (k:ℂ) ≠ 0 := by exact_mod_cast e.1
  simp only [volume,Complex.ofReal_mul]
  field_simp

theorem toStatic {T S : Tests} {k : ℝ} {u : XY → XY} (e : elementary u k)
    (eq : ∀ i x, T i (u x) = S i x) (cts : ∀ i, Continuous (T i))
    (h : Resolution Y S) : Static Y (u ∘ start.p) T := by
  obtain ⟨s,F,a,r,ha,q,h⟩ := h
  exact ⟨s,F,⟨r,a,ha,q⟩,atlas F a ha cts (post F a e eq h)⟩

theorem continuousPlain (Q : BinaryPolynomial) : Continuous (plain Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => unfold plain Faces59.readAt liftRat; simp; exact continuous_const
  | add P Q a b =>
    unfold plain Faces59.readAt liftRat at *
    simp only [map_add]
    exact a.add b
  | mul_X P i a =>
    unfold plain Faces59.readAt liftRat at *
    simp only [map_mul,MvPolynomial.map_X,MvPolynomial.eval_X]
    exact a.mul (by fin_cases i <;> simp <;> fun_prop)

theorem slopeField (B : PairData) : IsAlgebraic ℚ B.c ∧ IsAlgebraic ℚ B.c' := by
  let p : Polynomial ℚ := Polynomial.X^2 - Polynomial.C (slopes B).tr * Polynomial.X +
    Polynomial.C (slopes B).nm
  have tr : B.c+B.c' = ((slopes B).tr:ℝ) := (slopes B).trace
  have nm : B.c*B.c' = ((slopes B).nm:ℝ) := (slopes B).norm
  have nz : p ≠ 0 := by
    intro e
    have eq := congrArg (fun q : Polynomial ℚ => q.coeff 2) e
    simp [p,Polynomial.coeff_X_pow] at eq
  refine ⟨⟨p,nz,?_⟩,⟨p,nz,?_⟩⟩ <;>
    simp [p,← tr,← nm] <;> ring

def axesList (f A B : BinaryPolynomial) : Tests := ![plain A,plain B,plain f]
def productList (f A B : BinaryPolynomial) (D : PairData) : Tests :=
  let L := fun x => pair D (plain A x,plain B x)
  ![fun x => (L x).1*(L x).2,fun x => (L x).2,plain f]

/-- Only the two rational polynomials on the original plane, the algebraic
product and second factor, and the unchanged f. No universal surface. -/
def ListsAt (Y : Seat59.Fixed f) : Prop :=
  ∀ G : Lattice, reach G → ∀ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 →
    elementary (fun x => (plain A x,plain B x)) k →
    (∀ z, (plain A (start.p z),plain B (start.p z)) = G.p z) →
    Resolution Y (axesList f A B) ∧
      ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' →
        Resolution Y (productList f A B D)

theorem charts (work : ListsAt Y) : ChartsAt Y := by
  intro G hg Q rep
  obtain ⟨A,B,k,hk,e,r⟩ := coordinates G hg
  let u := fun x => (plain A x,plain B x)
  have iden : u ∘ start.p = G.p := funext r
  obtain ⟨a,b⟩ := work G hg A B k hk e r
  have axis (i) : Continuous (axesTests (plain Q) i) := by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    exact continuousPlain Q
  constructor
  · rw [← iden]
    refine toStatic e ?_ axis a
    intro i x
    fin_cases i
    · rfl
    · rfl
    exact globalReading rep A B r x
  intro D ht hr
  have co (i) : Continuous (productTests (plain Q ∘ undo D) i) := by
    fin_cases i
    · exact continuous_fst.mul continuous_snd
    · exact continuous_snd
    apply (continuousPlain Q).comp
    unfold undo Germs60.Slopes.xx Germs60.Slopes.yy
    fun_prop
  have same : pair D ∘ G.p = (pair D ∘ u) ∘ start.p := by rw [← iden]; rfl
  rw [same]
  refine toStatic (ecomp e (epair D)) ?_ co (b D ht hr (slopeField D).1 (slopeField D).2)
  intro i x
  fin_cases i
  · rfl
  · rfl
  change plain Q (undo D (pair D (u x))) = plain f x
  rw [left]
  exact globalReading rep A B r x

theorem bothProducts (work : ListsAt Y) (G : Lattice) (hg : reach G) (Q : BinaryPolynomial)
    (rep : Faces59.Represents f G Q) (D : PairData) (ht : D.t = 0) (hr : IsAlgebraic ℚ D.r) :
    Static Y G.p (axesTests (plain Q)) ∧
    Static Y (pair (unshift D) ∘ G.p) (productTests (plain Q ∘ undo (unshift D))) ∧
    Static Y (pair D ∘ G.p) (productTests (plain Q ∘ undo D)) := by
  obtain ⟨a,b⟩ := charts work G hg Q rep
  exact ⟨a,b _ rfl isAlgebraic_zero,b D ht hr⟩
end R27Real66
end

noncomputable section
namespace R27Real66
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 Filter
open R27Sector65
open scoped Topology Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
variable {f : BinaryPolynomial} {T : Blowup60.Tower f} (z : Reached T)

/-- Usable levels are selected only after intersecting the geometric and
valuation conditions. All ranks and real data below use this very C. -/
def Usable (r : ℕ) : Prop :=
  ∃ (h : f - r ≠ 0) (u : ∀ i, (Seat58.inc (f-r))⁻¹ ∈ (z.t.D.v i).R)
    (C : Seat59.Charts z.y.G z.t.D f r),
    let A : Seat59.Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
    ¬ (RigidPole A ∨ Composed A) ∧ ListsAt A

theorem synchronize (reg : Regular f) (hd : 0 < f.totalDegree)
    (often : ∃ᶠ r in atTop, Usable z r) (n : ℕ) :
    ∃ (r : ℕ) (_ : z.fixed.r < r) (_ : ∀ i, r ∉ z.t.bad i)
      (h : f - r ≠ 0) (u : ∀ i, (Seat58.inc (f-r))⁻¹ ∈ (z.t.D.v i).R)
      (C : Seat59.Charts z.y.G z.t.D f r) (j : ℕ) (Q : BinaryPolynomial),
      let A : Seat59.Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
      n < j ∧ A.adj.D*j+1 < Module.finrank ℚ (A.adj.W j) ∧
      Q ≠ 0 ∧ Q ∈ A.adj.W j ∧ (∀ i, Q * MvPolynomial.X i ∈ A.adj.W j) ∧
      ChartsAt A ∧ RealModels A := by
  obtain ⟨M,hm⟩ := (Set.finite_iUnion z.t.finite).bddAbove
  obtain ⟨r,⟨h,u,C,b,l⟩,gt⟩ := (often.and_eventually (eventually_gt_atTop (max M z.fixed.r))).exists
  have avoid (i) : r ∉ z.t.bad i := fun bad =>
    ((le_max_left _ _).trans_lt gt).not_ge (hm (Set.mem_iUnion.mpr ⟨i,bad⟩))
  let A : Seat59.Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
  have big : A.big := by
    by_contra no
    exact b ((lowTest A reg hd).mp (ceiling A no))
  obtain ⟨j,hj,m⟩ := excess A big n
  obtain ⟨Q,d,p,t⟩ := atPower A m
  have c := charts l
  exact ⟨r,(le_max_right _ _).trans_lt gt,avoid,h,u,C,j,Q,hj,m,d,p,t,c,modelsOfCharts c⟩

theorem oneAt (reg : Regular f) (hd : 0 < f.totalDegree) (r : ℕ)
    (avoid : ∀ i, r ∉ z.t.bad i) (ok : Usable z r) : OnePower z := by
  obtain ⟨h,u,C,b,l⟩ := ok
  let A : Seat59.Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
  have big : A.big := by
    by_contra no
    exact b ((lowTest A reg hd).mp (ceiling A no))
  obtain ⟨j,hj,m⟩ := excess A big 0
  exact ⟨r,avoid,h,u,C,j,hj,m,modelsOfCharts (charts l)⟩

/-- Keep the selected witnesses if they work. On a low line it suffices
to escape the two obstructions once, at one admissible level. -/
def Work (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    (∀ h : Y.big, Area58.LogFrame (Y.surface h) → ListsAt Y) ∧
    (¬Y.big → Low Y → RigidPole Y ∨ Composed Y →
      ∃ r, (∀ i, r ∉ z.t.bad i) ∧ Usable z r)

theorem remaining (tails : Tails) (w : Work tails) : R27Plane65.Remaining tails := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm
  obtain ⟨m,l⟩ := w cap f hf ns ng np nb nm cl gi cmp sm
  refine ⟨fun b F => modelsOfCharts (charts (m b F)),?_⟩
  intro no low
  have hd := Origin62.positive f ns
  have reg := domainRegular f _ ns
  obtain ⟨r,ok,g⟩ := l no low ((lowTest Y reg hd).mp low)
  exact oneAt z reg hd r ok g

theorem selected (tails : Tails) (w : Work tails) :
    R27Smooth62.PlaneWork target (planeT further (endGoal tails)) :=
  planes tails (remaining tails w)

theorem application (tv : TVSpec) (tails : Tails)
    (sectors : R27Smooth62.SectorWork target (sectorT further (endGoal tails)))
    (w : Work tails) : PolynomialValues.Statement :=
  R27Canonical64.application tv tails sectors (selected tails w)

theorem powerIso {S : Scheme.{0}} {M N : S.Modules} (e : M ≅ N) (j : ℕ) :
    Nonempty (tensorPow M j ≅ tensorPow N j) := by
  induction j with
  | zero => exact ⟨Iso.refl _⟩
  | succ j ih =>
    obtain ⟨u⟩ := ih
    have eq (A : S.Modules) : tensorPow A (j+1) = tensor (tensorPow A j) A :=
      Function.iterate_succ_apply' (fun B => tensor B A) j _
    rw [eq,eq]
    exact ⟨R27Line65.tensors u e⟩

theorem sameRank {S : Scheme.{0}} (π : S ⟶ sp ℚ) {M N : S.Modules} (e : M ≅ N) (j : ℕ) :
    dimensionOfSections π (tensorPow M j) = dimensionOfSections π (tensorPow N j) := by
  obtain ⟨a⟩ := powerIso e j
  let _ := globals π (tensorPow M j)
  let _ := globals π (tensorPow N j)
  let l : Γ(tensorPow M j,⊤) →ₗ[ℚ] Γ(tensorPow N j,⊤) :=
    (a.hom.app ⊤).hom.toRatLinearMap
  exact (LinearEquiv.ofBijective l (EndCharts64.iso_bij a ⊤)).finrank_eq

open R27Terminal63.Critical
variable (t : Trace z.y)

def General (r : ℕ) : Prop := ∀ i, r ∉ exceptions z.y z.free t i
def Intrinsic : Prop := Big z.y.G.π (R27Line65.fixed z.y)

theorem generalRank (hd : 0 < f.totalDegree) {r : ℕ} (hr : General z t r) (j : ℕ) :
    dimensionOfSections z.y.G.π (tensorPow (Seat59.logLine z.y.G f r) j) =
      dimensionOfSections z.y.G.π (tensorPow (R27Line65.fixed z.y) j) := by
  obtain ⟨e⟩ := R27Line65.levelIso z.y z.free t r hr (everyLevel f hd r).1
  exact sameRank _ e j

theorem generalBig (hd : 0 < f.totalDegree) {r : ℕ} (hr : General z t r) :
    Big z.y.G.π (Seat59.logLine z.y.G f r) ↔ Intrinsic z := by
  unfold Intrinsic Big
  simp only [generalRank z t hd hr]

open MvPolynomial in
theorem derivativeWitness (hd : 0 < f.totalDegree) : ∃ i, pderiv i f ≠ 0 := by
  by_contra! h
  apply hd.ne'
  apply (totalDegree_eq_zero_iff _ f).mpr
  intro m hm i
  by_contra ne
  let u := Finsupp.single i (1:ℕ)
  have le : u ≤ m := by
    intro j
    by_cases e : i = j
    · subst j
      simpa [u] using Nat.one_le_iff_ne_zero.mpr ne
    simp [u,e]
  have eq := coeff_pderiv (i := i) f (m-u)
  rw [h,show m-u+Finsupp.single i 1 = m from tsub_add_cancel_of_le le] at eq
  exact (mul_ne_zero (mem_support_iff.mp hm) (by positivity)) eq.symm

theorem fewFactors (f a : BinaryPolynomial) (ha : a ≠ 0) :
    {r : ℕ | ∃ p : BinaryPolynomial, Prime p ∧ p ∣ a ∧ p ∣ f-r}.Finite := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ a h =>
    apply Set.finite_empty.subset
    rintro r ⟨p,hp,hpa,_⟩
    exact (hp.not_isUnit (isUnit_of_dvd_unit hpa h)).elim
  | h₃ a p na hp ih =>
    have single : {r : ℕ | p ∣ f-r}.Subsingleton := by
      intro r hr s hs
      by_contra ne
      have d : p ∣ (s:BinaryPolynomial)-r := by
        simpa using dvd_sub (show p ∣ f-r from hr) (show p ∣ f-s from hs)
      have u := (isUnit_iff_ne_zero.mpr (show (s:ℚ)-r ≠ 0 from
        sub_ne_zero.mpr (by exact_mod_cast Ne.symm ne))).map (MvPolynomial.C (σ := Fin 2))
      exact hp.not_isUnit (isUnit_of_dvd_unit d (by simpa using u))
    apply (single.finite.union (ih na)).subset
    rintro r ⟨q,hq,d,b⟩
    rcases hq.dvd_or_dvd d with e|e
    · exact Or.inl (dvd_trans ((hq.irreducible.dvd_symm hp.irreducible) e) b)
    exact Or.inr ⟨q,hq,e,b⟩

open MvPolynomial in
theorem reducedLevels (hd : 0 < f.totalDegree) :
    {r : ℕ | ¬ Squarefree (f-r)}.Finite := by
  obtain ⟨i,h⟩ := derivativeWitness hd
  apply (fewFactors f _ h).subset
  intro r bad
  change ¬ ∀ a : BinaryPolynomial, a*a ∣ f-r → IsUnit a at bad
  push Not at bad
  obtain ⟨a,⟨b,eq⟩,na⟩ := bad
  have ne : a ≠ 0 := by
    rintro e
    apply (everyLevel f hd r).1
    simp [eq,e]
  obtain ⟨p,hp,d⟩ := WfDvdMonoid.exists_irreducible_factor na ne
  refine ⟨p,hp.prime,d.trans ?_,d.trans ⟨a*b,by rw [eq,mul_assoc]⟩⟩
  refine ⟨(pderiv i a * b + pderiv i a * b) + a * pderiv i b,?_⟩
  have u := congrArg (pderiv i) eq
  rw [map_sub,Derivation.map_natCast,sub_zero,pderiv_mul,pderiv_mul] at u
  rw [u]
  ring

/-- A level determined by the terminal and trace before any growth, metric,
or real resolution is requested. Its three sorts of exclusions are independent. -/
structure Meeting where
  r : ℕ
  later : z.fixed.r < r
  good : ∀ i, r ∉ z.t.bad i
  regular : General z t r
  reduced : Squarefree (f-r)
  h : f-r ≠ 0
  u : ∀ i, (Seat58.inc (f-r))⁻¹ ∈ (z.t.D.v i).R
  C : Seat59.Charts z.y.G z.t.D f r

abbrev Meeting.A (m : Meeting z t) : Seat59.Fixed f :=
  ⟨z.y.G,z.t.D,m.r,m.h,m.u,m.C⟩

theorem meetings (hd : 0 < f.totalDegree) (n : ℕ) :
    ∃ m : Meeting z t, n < m.r := by
  let _ := z.t.D.fin
  obtain ⟨a,ha⟩ := (Set.finite_iUnion z.t.finite).bddAbove
  obtain ⟨b,hb⟩ := (Set.finite_iUnion (fun i => (z.t.D.v i).vertical f)).bddAbove
  obtain ⟨c,hc⟩ := (Set.finite_iUnion (family z.y z.free t).1).bddAbove
  obtain ⟨d,hd'⟩ := (reducedLevels hd).bddAbove
  let r := n + z.fixed.r + a + b + c + d + 1
  have skip (i) : r ∉ z.t.bad i := fun h =>
    (show a < r by unfold r; omega).not_ge (ha (Set.mem_iUnion.mpr ⟨i,h⟩))
  have no (i) : f-r ∉ (z.t.D.v i).above 0 := fun h =>
    (show b < r by unfold r; omega).not_ge (hb (Set.mem_iUnion.mpr ⟨i,h⟩))
  have ok : General z t r := fun i h =>
    (show c < r by unfold r; omega).not_ge (hc (Set.mem_iUnion.mpr ⟨i,h⟩))
  have sf : Squarefree (f-r) := by
    by_contra bad
    exact (show d < r by unfold r; omega).not_ge (hd' bad)
  have ne := (everyLevel f hd r).1
  obtain ⟨C⟩ := z.t.charts r skip ne
  exact ⟨⟨r,by unfold r; omega,skip,ok,sf,ne,fun i => (z.t.D.v i).inverse (no i),C⟩,
    show n < r by unfold r; omega⟩

def meet (hd : 0 < f.totalDegree) : Meeting z t := (meetings z t hd 0).choose

theorem rankAt (hd : 0 < f.totalDegree) (m : Meeting z t) (j : ℕ) :
    Module.finrank ℚ ((Meeting.A z t m).adj.W j) =
      dimensionOfSections z.y.G.π (tensorPow (R27Line65.fixed z.y) j) :=
  ((Meeting.A z t m).adj.rank j).symm.trans (generalRank z t hd m.regular j)

end R27Real66
end

noncomputable section
namespace R27Real66
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 R27Terminal63 R27Terminal63.Critical EndCharts64
open R27Line65 R27Canonical64
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000

variable {S : Scheme.{0}} {M N L B : S.Modules}

/-- Compare sections on every open by multiplication in stalk coordinates.
No zero cokernel condition is imposed. -/
def Embeds (M N : S.Modules) : Prop :=
  ∃ (c : StalkCoordinates M) (b : StalkCoordinates N) (k : ∀ x : S, O x),
    (∀ x, k x ≠ 0) ∧ ∀ U (s : Γ(M,U)), ∃ t : Γ(N,U),
      ∀ x (h : x ∈ U), b x (germ N t x h) = k x * c x (germ M s x h)

theorem sameEmbeds (c : StalkCoordinates M) : Embeds M M := by
  refine ⟨c,c,fun _ => 1,fun _ => one_ne_zero,fun U s => ⟨s,fun x h => ?_⟩⟩
  rw [one_mul]

theorem splitNear (line : IsLine L) (U : S.Opens) (s : Γ(tensor M L,U)) (x : S)
    (hx : x ∈ U) :
    ∃ V : S.Opens, ∃ i : V ≤ U, x ∈ V ∧ ∃ (a : Γ(M,V)) (b : Γ(L,V)),
      ∀ y (h : y ∈ V), germ (tensor M L) (pairSec M L a b) y h =
        germ (tensor M L) s y (i h) := by
  obtain ⟨W,hw,⟨e⟩⟩ := line x
  obtain ⟨d,hd⟩ := putStalk M L e.symm x hw
  obtain ⟨V,j,hv,a,ha⟩ := near M x (show x ∈ U ⊓ W from ⟨hx,hw⟩)
    (d.symm (germ (tensor M L) s x hx))
  let i : V ≤ U := j.trans inf_le_left
  let l : V ≤ W := j.trans inf_le_right
  let b := Frames.times L W e.symm l 1
  have eq : germ (tensor M L) (pairSec M L a b) x hv =
      germ (tensor M L) (cutM (tensor M L) i s) x hv := by
    rw [gcut]
    exact (hd V l hv a).symm.trans ((congrArg d ha).trans (d.apply_symm_apply _))
  obtain ⟨Z,k,hz,h⟩ := spreadEq x hv eq
  refine ⟨Z,k.trans i,hz,cutM M k a,cutM L k b,fun y p => ?_⟩
  rw [← restrictPair,gcut,h y p,gcut]

theorem tensorEmbeds [IsIntegral S] (a : Embeds M N) (d : Embeds L B)
    (l : IsLine L) (r : IsLine B) : Embeds (tensor M L) (tensor N B) := by
  obtain ⟨c,b,k,n,h⟩ := a
  obtain ⟨u,v,w,m,g⟩ := d
  obtain ⟨P⟩ := lawsOfLine _ l
  obtain ⟨Q⟩ := lawsOfLine _ r
  refine ⟨P.step c u,Q.step b v,fun x => k x*w x,fun x => mul_ne_zero (n x) (m x),?_⟩
  intro U s
  let z := fun x : ↥U => (Q.step b v x.val).symm
    (k x.val*w x.val * P.step c u x.val (germ _ s x.val x.property))
  suffices sol : ∃ t : Γ(tensor N B,U), ∀ x (p : x ∈ U), germ _ t x p = z ⟨x,p⟩ by
    obtain ⟨t,ht⟩ := sol
    exact ⟨t,fun x p => (Q.step b v x).eq_symm_apply.mp (ht x p)⟩
  apply realizeByGerms _ z
  rintro ⟨x,hx⟩
  obtain ⟨V,i,hv,A,D,e⟩ := splitNear l U s x hx
  obtain ⟨a,ha⟩ := h V A
  obtain ⟨t,ht⟩ := g V D
  refine ⟨V,i,hv,pairSec N B a t,fun y p => ?_⟩
  apply (Q.step b v y).injective
  unfold z
  dsimp only
  rw [LinearEquiv.apply_symm_apply,← e y p,Q.pairFormula,P.pairFormula,ha,ht]
  ring

theorem powersEmbed [IsIntegral S] (a : Embeds M N) (l : IsLine M) (r : IsLine N)
    (j : ℕ) : Embeds (tensorPow M j) (tensorPow N j) := by
  induction j with
  | zero =>
    obtain ⟨P⟩ := lawsOfLine _ l
    exact sameEmbeds P.unit
  | succ j ih =>
    have eq (A : S.Modules) : tensorPow A (j+1) = tensor (tensorPow A j) A :=
      Function.iterate_succ_apply' (fun B => tensor B A) j _
    rw [eq,eq]
    exact tensorEmbeds ih a l r

theorem injectGlobals [IsIntegral S] (π : S ⟶ sp ℚ) (a : Embeds M N) :
    letI := globals π M
    letI := globals π N
    ∃ F : Γ(M,⊤) →ₗ[ℚ] Γ(N,⊤), Function.Injective F := by
  let _ := globals π M
  let _ := globals π N
  obtain ⟨c,b,k,n,h⟩ := a
  choose t ht using h ⊤
  let F : Γ(M,⊤) →ₗ[ℚ] Γ(N,⊤) := AddMonoidHom.toRatLinearMap
    { toFun := t
      map_zero' := by
        apply germ_ext N
        intro x hx
        apply (b x).injective
        rw [ht]
        simp [germ]
      map_add' := by
        intro z w
        apply germ_ext N
        intro x hx
        apply (b x).injective
        rw [ht,show germ N (t z + t w) x hx = germ N (t z) x hx + germ N (t w) x hx
          from map_add (N.presheaf.germ ⊤ x hx).hom _ _,map_add,ht,ht,
          show germ M (z+w) x hx = germ M z x hx + germ M w x hx
          from map_add (M.presheaf.germ ⊤ x hx).hom _ _,map_add,mul_add] }
  refine ⟨F,fun z w e => ?_⟩
  apply germ_ext M
  intro x hx
  apply (c x).injective
  apply mul_left_cancel₀ (n x)
  rw [← ht,← ht,show t z = t w from e]

/-- An effective difference, tested by the actual stalk equations of the
two distinguished sections. The multiplier need not be invertible. -/
theorem effective [IsIntegral S] (a : StalkCoordinates M) (b : StalkCoordinates N)
    (s : Γ(M,⊤)) (t : Γ(N,⊤))
    (nz : ∀ x, b x (germ N t x trivial) ≠ 0)
    (le : ∀ x, a x (germ M s x trivial) ∣ b x (germ N t x trivial)) :
    Embeds M N := by
  choose k hk using le
  have ne (x) : a x (germ M s x trivial) ≠ 0 := left_ne_zero_of_mul ((hk x) ▸ nz x :
    a x (germ M s x trivial)*k x ≠ 0)
  refine ⟨a,b,k,fun x => right_ne_zero_of_mul (by rw [← hk x]; exact nz x),?_⟩
  intro U z
  let v := fun x : ↥U => (b x.val).symm (k x.val * a x.val (germ M z x.val x.property))
  suffices sol : ∃ u : Γ(N,U), ∀ x (p : x ∈ U), germ _ u x p = v ⟨x,p⟩ by
    obtain ⟨u,hu⟩ := sol
    exact ⟨u,fun x p => (b x).eq_symm_apply.mp (hu x p)⟩
  apply realizeByGerms _ v
  rintro ⟨x,hx⟩
  obtain ⟨A,ha,d,ed⟩ := S.presheaf.exists_germ_eq (x := x) (a x (germ M s x trivial))
  obtain ⟨B,hb,c,ec⟩ := S.presheaf.exists_germ_eq (x := x) (a x (germ M z x hx))
  obtain ⟨D,hd,w,ew⟩ := N.presheaf.exists_germ_eq (x := x) (v ⟨x,hx⟩)
  let W := (U ⊓ A) ⊓ (B ⊓ D)
  have h : x ∈ W := ⟨⟨hx,ha⟩,hb,hd⟩
  let u : W ≤ U := inf_le_left.trans inf_le_left
  let i : W ≤ A := inf_le_left.trans inf_le_right
  let j : W ≤ B := inf_le_right.trans inf_le_left
  let l : W ≤ D := inf_le_right.trans inf_le_right
  let d' := EndCharts64.res i d
  let c' := EndCharts64.res j c
  let w' := cutM N l w
  have de : atO W x h d' = a x (germ M s x trivial) := (at_res i x h d).trans ed
  have ce : atO W x h c' = a x (germ M z x hx) := (at_res j x h c).trans ec
  have src : germ M (d' • cutM M u z) x h = germ M (c' • cutM M le_top s) x h := by
    apply (a x).injective
    rw [gsmul,gsmul,gcut,gcut,map_smul,map_smul,de,ce,smul_eq_mul,smul_eq_mul,mul_comm]
  have dst : germ N (d' • w') x h = germ N (c' • cutM N le_top t) x h := by
    apply (b x).injective
    change germ N w x hd = (b x).symm (k x * a x (germ M z x hx)) at ew
    unfold w'
    rw [gsmul,gsmul,gcut,gcut,ew,map_smul,map_smul,de,ce,smul_eq_mul,smul_eq_mul,
      LinearEquiv.apply_symm_apply,hk]
    ring
  obtain ⟨P,p,hp,src'⟩ := spreadEq x h src
  obtain ⟨Q,q,hq,dst'⟩ := spreadEq x h dst
  refine ⟨P ⊓ Q,(inf_le_left.trans p).trans u,⟨hp,hq⟩,
    cutM N (inf_le_right.trans q) w',fun y hy => ?_⟩
  have r := congrArg (a y) (src' y hy.1)
  have m := congrArg (b y) (dst' y hy.2)
  rw [gsmul,gsmul,gcut,gcut,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at r
  rw [gsmul,gsmul,gcut N (V := W) le_top,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hk] at m
  have nd : d' ≠ 0 := by
    intro e
    apply ne x
    rw [← de,e,map_zero]
  have : Nonempty ↥W := ⟨⟨x,h⟩⟩
  have n : atO W y (p hy.1) d' ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral _ y (p hy.1))).mpr nd
  apply (b y).injective
  unfold v
  dsimp only
  rw [gcut,LinearEquiv.apply_symm_apply]
  apply mul_left_cancel₀ n
  rw [m,mul_left_comm _ (k y),r]
  ring

variable {f : BinaryPolynomial} (y : State f) (hy : free y)
include hy in
theorem sectionNonzero (r : ℕ) (ne : f-r ≠ 0) (x : y.G.X) :
    germ y.L (sectionAt y r) x trivial ≠ 0 := by
  have miss : y.G.base.ι (⊥ : PrimeSpectrum BinaryPolynomial) ∉ fibre y hy r := by
    intro eq
    exact ne ((planeLevel y hy r ⊥).mp eq)
  let V : y.G.X.Opens := ⟨(fibre y hy r)ᶜ,(fibreClosed y hy r).isOpen_compl⟩
  have a : ξ y ∈ V := inside y ⟨⟨_,miss⟩⟩
  obtain ⟨e,h⟩ := off y hy r (ξ y) a
  intro bad
  have eq : germ y.L (sectionAt y r) x trivial = germ y.L (0 : Γ(y.L,⊤)) x trivial :=
    bad.trans (map_zero (y.L.presheaf.germ ⊤ x trivial).hom).symm
  obtain ⟨W,_,hw,p⟩ := spreadEq (U := ⊤) x trivial eq
  apply h.ne_zero
  rw [p _ (inside y (U := W) ⟨⟨x,hw⟩⟩),
    show germ y.L (0 : Γ(y.L,⊤)) (ξ y) trivial = 0 from map_zero (y.L.presheaf.germ ⊤ _ trivial).hom,map_zero]

include hy in
theorem totalMember (r : ℕ) (x : y.G.X) :
    ∃ e : stalk y.L x ≃ₗ[O x] O x, ∀ a ∈ idealAt (vanishing (infinitySet y)) x,
      a * e (germ y.L (sectionAt y r) x trivial) ∈
        @idealAt y.G.X (Seat59.divisor y.G.base f r) x := by
  by_cases hit : x ∈ fibre y hy r
  · have mem : x ∈ finiteDomain y hy := ⟨_,(show morphism y hy x = level r from hit).symm⟩
    obtain ⟨V,hV⟩ := Set.mem_iUnion.mp ((coverFinite y hy).choose_spec mem)
    obtain ⟨_,hx⟩ := Set.mem_iUnion.mp hV
    obtain ⟨b,_,hb⟩ := onFinite y hy V r x hx
    refine ⟨b,fun a ha => ?_⟩
    erw [reducedAt y hy V x hx r,hb]
    refine ⟨Ideal.mul_mem_right _ _ ha,Ideal.le_radical ?_⟩
    exact Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨b,_⟩ := off y hy r x hit
  refine ⟨b,fun a ha => ?_⟩
  erw [offFibre y hy r x hit]
  exact Ideal.mul_mem_right _ _ ha

include hy in
theorem reducedToTotal (r : ℕ) (ne : f-r ≠ 0) {F : y.G.X.Modules}
    (line : @LineOf y.G.X (Seat59.divisor y.G.base f r) F) :
    Embeds F (tensor (wallLine y) y.L) := by
  obtain ⟨_,s,hs⟩ := line
  obtain ⟨_,t,ht⟩ := wallIsLine y
  choose c hc using hs
  choose a ha using ht
  choose b hb using totalMember y hy r
  obtain ⟨Q⟩ := lawsOfLine _ y.line
  apply effective c (Q.step a b) s (pairSec _ _ t (sectionAt y r))
  · intro x
    erw [Q.pairFormula a b t (sectionAt y r) x trivial]
    exact mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp (ha x).2)
      ((map_ne_zero_iff _ (b x).injective).mpr (sectionNonzero y hy r ne x))
  intro x
  erw [Q.pairFormula a b t (sectionAt y r) x trivial,← Ideal.mem_span_singleton,← (hc x).1]
  apply hb x
  rw [(ha x).1]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem rankMono [IsIntegral S] (π : S ⟶ sp ℚ) (a : Embeds M N)
    (l : IsLine M) (r : IsLine N) (j : ℕ)
    (fin : letI := globals π (tensorPow N j); Module.Finite ℚ Γ(tensorPow N j,⊤)) :
    dimensionOfSections π (tensorPow M j) ≤ dimensionOfSections π (tensorPow N j) := by
  let _ := globals π (tensorPow M j)
  let _ := globals π (tensorPow N j)
  let _ : Module.Finite ℚ Γ(tensorPow N j,⊤) := fin
  obtain ⟨F,h⟩ := injectGlobals π (powersEmbed a l r j)
  exact LinearMap.finrank_le_finrank_of_injective h

theorem fixedFinite (A : Fixed f) (j : ℕ) :
    letI := globals A.G.π (tensorPow A.bundle j)
    Module.Finite ℚ Γ(tensorPow A.bundle j,⊤) := by
  let _ := globals A.G.π (tensorPow A.bundle j)
  let _ := boxFinite (A.adj.D*j)
  let _ := Module.Finite.of_injective (Submodule.inclusion (A.adj.limit j))
    (Submodule.inclusion_injective (A.adj.limit j))
  exact Module.Finite.of_injective (A.adj.extend j).symm.toLinearMap (A.adj.extend j).symm.injective

theorem finiteIso (π : S ⟶ sp ℚ) (e : M ≅ N) (j : ℕ)
    (fin : letI := globals π (tensorPow M j); Module.Finite ℚ Γ(tensorPow M j,⊤)) :
    letI := globals π (tensorPow N j)
    Module.Finite ℚ Γ(tensorPow N j,⊤) := by
  let _ := globals π (tensorPow M j)
  let _ := globals π (tensorPow N j)
  let _ : Module.Finite ℚ Γ(tensorPow M j,⊤) := fin
  obtain ⟨g⟩ := powerIso e j
  let F : Γ(tensorPow M j,⊤) →ₗ[ℚ] Γ(tensorPow N j,⊤) :=
    (g.hom.app ⊤).hom.toRatLinearMap
  exact Module.Finite.of_surjective F (iso_bij g ⊤).surjective

open R27Smooth62 R27Plane65 Filter
variable {T : Tower f} (z : Reached T) (t : Trace z.y)

/-- Arbitrary reduced level versus a canonical good one. A vertical component
or a multiple fibre can make the effective comparison strict. -/
theorem dominates (hd : 0 < f.totalDegree) {r : ℕ}
    {h : f-r ≠ 0} {u : ∀ i, (Seat58.inc (f-r))⁻¹ ∈ (z.t.D.v i).R}
    (C : Charts z.y.G z.t.D f r) (m : Meeting z t) (j : ℕ) :
    let A : Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
    Module.finrank ℚ (A.adj.W j) ≤ Module.finrank ℚ ((Meeting.A z t m).adj.W j) := by
  let A : Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
  let G := Meeting.A z t m
  let K := R27Canonical64.K z.y
  let l : IsLine K := (R27Canonical64.canonical z.y).1
  obtain ⟨i⟩ := selectedIso (ξ z.y) A.chosen (R27Canonical64.canonical z.y) C.lineOf
  obtain ⟨b⟩ := levelIso z.y z.free t m.r m.regular m.h
  obtain ⟨F,_⟩ := Frames.localFrames K l
  have e : Embeds (tensor K C.F) (R27Line65.fixed z.y) :=
    tensorEmbeds (sameEmbeds F.basis) (reducedToTotal z.y z.free r h C.lineOf)
      C.lineOf.1 (tensorLine (wallIsLine z.y).1 z.y.line)
  have bound := rankMono z.y.G.π e (tensorLine l C.lineOf.1) (fixedLine z.y) j
    (finiteIso z.y.G.π b j (fixedFinite G j))
  exact le_trans ((A.adj.rank j).symm.trans (sameRank _ i j)).le
    (bound.trans (rankAt z t hd m j).symm.le)

include t in
theorem intrinsicOfBig (hd : 0 < f.totalDegree) {r : ℕ}
    (h : f-r ≠ 0) (u : ∀ i, (Seat58.inc (f-r))⁻¹ ∈ (z.t.D.v i).R)
    (C : Charts z.y.G z.t.D f r)
    (big : (⟨z.y.G,z.t.D,r,h,u,C⟩ : Fixed f).big) : Intrinsic z := by
  let A : Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
  let m := meet z t hd
  obtain ⟨d,dim,B,g⟩ := big
  refine ⟨d,dim,B,g.mono fun j hj => hj.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [A.adj.rank,← rankAt z t hd m]
  exact dominates z t hd (h := h) (u := u) C m j

/-- This obstruction lives on the fixed line. It is independent of the
level, chart equations, and the old order of the chosen plane frame. -/
def LinearGrowth : Prop :=
  ∃ D : ℕ, ∀ j : ℕ, dimensionOfSections z.y.G.π
    (tensorPow (R27Line65.fixed z.y) j) ≤ D*j+1

include t in
theorem growthTest (hd : 0 < f.totalDegree) : Intrinsic z ↔ ¬LinearGrowth z := by
  constructor
  · rintro ⟨d,h,C,g⟩ ⟨D,w⟩
    have eq : d = 2 := by exact_mod_cast h.symm.trans z.y.dim
    subst d
    obtain ⟨j,a,b⟩ := (g.and_eventually (eventually_gt_atTop (C*(D+1)))).exists
    rw [pow_two] at a
    have le := a.trans (Nat.mul_le_mul_left _ ((w j).trans
      (Nat.add_le_add_left (show 1 ≤ j from (Nat.zero_le _).trans_lt b) _)))
    have v : j*j ≤ C*(D+1)*j := by
      rw [mul_assoc,add_mul,one_mul]
      exact le
    exact (Nat.mul_lt_mul_of_pos_right b ((Nat.zero_le _).trans_lt b)).not_ge v
  intro no
  let m := meet z t hd
  let A := Meeting.A z t m
  apply (generalBig z t hd m.regular).mp
  by_contra bad
  apply no
  refine ⟨A.adj.D,fun j => ?_⟩
  rw [← rankAt z t hd m j]
  exact ceiling A bad j

include t in
theorem necessary (hd : 0 < f.totalDegree) (one : OnePower z) : ¬LinearGrowth z := by
  obtain ⟨r,_,h,u,C,j,hj,m,_⟩ := one
  let A : Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
  exact (growthTest z t hd).mp (intrinsicOfBig z t hd h u C
    (A.growth.mpr ⟨j,hj,atPower A m⟩))

theorem paired (hd : 0 < f.totalDegree) (m : Meeting z t) (g : ¬LinearGrowth z)
    (l : ListsAt (Meeting.A z t m)) (n : ℕ) :
    let A := Meeting.A z t m
    ∃ (j : ℕ) (Q : BinaryPolynomial), n < j ∧
      A.adj.D*j+1 < Module.finrank ℚ (A.adj.W j) ∧ Q ≠ 0 ∧
      Q ∈ A.adj.W j ∧ (∀ i, Q * MvPolynomial.X i ∈ A.adj.W j) ∧
      ChartsAt A ∧ RealModels A := by
  let A := Meeting.A z t m
  have b : A.big := (generalBig z t hd m.regular).mpr ((growthTest z t hd).mpr g)
  obtain ⟨j,hj,m⟩ := excess A b n
  obtain ⟨Q,q,a,d⟩ := atPower A m
  exact ⟨j,Q,hj,m,q,a,d,charts l,modelsOfCharts (charts l)⟩

theorem oneIff (hd : 0 < f.totalDegree) (m : Meeting z t)
    (l : ∀ h : (Meeting.A z t m).big,
      Area58.LogFrame ((Meeting.A z t m).surface h) → ListsAt (Meeting.A z t m)) :
    OnePower z ↔ ¬LinearGrowth z := by
  refine ⟨necessary z t hd,fun g => ?_⟩
  let A := Meeting.A z t m
  have b : A.big := (generalBig z t hd m.regular).mpr ((growthTest z t hd).mpr g)
  obtain ⟨j,_,hj,large,_,_,_,_,models⟩ := paired z t hd m g (l b (A.strip b)) 0
  exact ⟨m.r,m.good,m.h,m.u,m.C,j,hj,large,models⟩

include t in
theorem allLow (hd : 0 < f.totalDegree) :
    LinearGrowth z ↔ ∀ (r : ℕ) (_ : ∀ i, r ∉ z.t.bad i)
      (h : f-r ≠ 0) (u : ∀ i, (Seat58.inc (f-r))⁻¹ ∈ (z.t.D.v i).R)
      (C : Charts z.y.G z.t.D f r), Low (⟨z.y.G,z.t.D,r,h,u,C⟩ : Fixed f) := by
  constructor
  · intro g r _ h u C
    exact ceiling _ (fun b => (growthTest z t hd).mp (intrinsicOfBig z t hd h u C b) g)
  intro small
  let m := meet z t hd
  by_contra no
  have big := (generalBig z t hd m.regular).mpr ((growthTest z t hd).mpr no)
  exact (lowIff (Meeting.A z t m)).mp (small m.r m.good m.h m.u m.C) big

theorem moveLists {A Y : Fixed f} (same : A.G = Y.G)
    (level : Squarefree (f - (Y.r:BinaryPolynomial)) → A.r = Y.r)
    (l : ListsAt A) : ListsAt Y := by
  have move {S} (w : Resolution A S) : Resolution Y S := by
    obtain ⟨s,F,a,guard,p,r,d⟩ := w
    cases A
    cases Y
    simp only at same
    subst_vars
    refine ⟨s,F,a,fun sf => (guard (by rw [level sf]; exact sf)).trans (level sf),p,r,?_⟩
    exact d
  intro G hg B D k hk e eq
  obtain ⟨a,b⟩ := l G hg B D k hk e eq
  exact ⟨move a,fun i hi x y w => move (b i hi x y w)⟩

open scoped Classical
def Needs (A : Fixed f) : Prop := ∀ h : A.big, Area58.LogFrame (A.surface h) → ListsAt A

/-- Request one family, at exactly one of the two surfaces. The target can
specify a squarefree selected big level even when it is not general. -/
def AtOne (m : Meeting z t) : Prop :=
  if Squarefree (f - (z.fixed.r:BinaryPolynomial)) ∧ z.fixed.big then Needs z.fixed
  else Needs (Meeting.A z t m)

theorem finishOne (hd : 0 < f.totalDegree) (m : Meeting z t) (data : AtOne z t m)
    (escape : ¬z.fixed.big → Low z.fixed → ¬LinearGrowth z) :
    (∀ h : z.fixed.big, Area58.LogFrame (z.fixed.surface h) → ChartsAt z.fixed) ∧
    (¬z.fixed.big → Low z.fixed → OnePower z) := by
  unfold AtOne at data
  split at data
  · rename_i ok
    exact ⟨fun h F => charts (data h F),fun no => (no ok.2).elim⟩
  rename_i skip
  refine ⟨?_,fun no l => (oneIff z t hd m data).mpr (escape no l)⟩
  intro h _
  have g := intrinsicOfBig z t hd z.fixed.genuine z.fixed.inv z.fixed.C h
  let A := Meeting.A z t m
  have b : A.big := (generalBig z t hd m.regular).mpr g
  exact charts (moveLists (A := A) rfl (fun sf => (skip ⟨sf,h⟩).elim) (data b (A.strip b)))

end R27Real66
end

noncomputable section
namespace R27Real66
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 Filter
open scoped Topology Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 220000

/-- All original plane guards, one preselected squarefree line for real
resolution and a level-independent growth obstruction on the low branch. -/
def Residual (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    AtOne z t (meet z t hd) ∧ (¬Y.big → Low Y → ¬LinearGrowth z)

theorem exactCharts (tails : Tails) (w : Residual tails) :
    ∀ cap f hf ns ng np nb nm,
      let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
      let Y := z.fixed
      let P := pencil target z
      Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
      Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
      (∀ h : Y.big, Area58.LogFrame (Y.surface h) → ChartsAt Y) ∧
      (¬Y.big → Low Y → OnePower z) := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm
  obtain ⟨work,low⟩ := w cap f hf ns ng np nb nm cl gi cmp sm
  exact finishOne z _ (Origin62.positive f ns) _ work low

theorem discharge (tails : Tails) (w : Residual tails) : R27Plane65.Remaining tails := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm
  obtain ⟨m,l⟩ := exactCharts tails w cap f hf ns ng np nb nm cl gi cmp sm
  exact ⟨fun h F => modelsOfCharts (m h F),l⟩

theorem finalPlanes (tails : Tails) (w : Residual tails) :
    R27Smooth62.PlaneWork target (planeT further (endGoal tails)) :=
  planes tails (discharge tails w)

theorem finalApplication (tv : TVSpec) (tails : Tails)
    (sectors : R27Smooth62.SectorWork target (sectorT further (endGoal tails)))
    (w : Residual tails) : PolynomialValues.Statement :=
  R27Canonical64.application tv tails sectors (finalPlanes tails w)

end R27Real66
end
