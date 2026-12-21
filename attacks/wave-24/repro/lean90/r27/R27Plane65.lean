import R27Canonical64
import R27Plane65Germs

/-! A factorization criterion for the local real input. The finite charts
are handled additively. At a pole only the finite unit and the two active
axis ratios have limits. -/
noncomputable section
namespace R27Plane65
open Area58 Filter Row27
open scoped Topology Classical
set_option maxHeartbeats 2000000
abbrev Param := Plane × XY

def factorLimit (L : Filter Param) (x y : Param → ℝ) : Prop :=
  ∃ (a b u : Param → ℝ) (m n : ℤ),
    Tendsto a L (𝓝 1) ∧ Tendsto b L (𝓝 1) ∧ Tendsto u L (𝓝 1) ∧
    ∀ᶠ q in L, y q = x q * (u q * a q ^ m * b q ^ n)

theorem factorRatio {L : Filter Param} {x y : Param → ℝ} (h : factorLimit L x y) :
    ∃ t : Param → ℝ, Tendsto t L (𝓝 1) ∧ ∀ᶠ q in L, y q = x q * t q := by
  obtain ⟨a,b,u,m,n,ha,hb,hu,eq⟩ := h
  refine ⟨_,?_,eq⟩
  simpa using (hu.mul (ha.zpow₀ m (Or.inl one_ne_zero))).mul (hb.zpow₀ n (Or.inl one_ne_zero))

theorem normalizeReading {L : Filter Param} {x y : Param → ℝ}
    (h : Tendsto (fun q => y q - x q) L (𝓝 0) ∨ factorLimit L x y) :
    Tendsto (fun q => (y q - x q) / scaleOf (x q)) L (𝓝 0) := by
  have hs (q) : 1 ≤ scaleOf (x q) := le_max_left _ _
  have pos (q) : 0 < scaleOf (x q) := zero_lt_one.trans_le (hs q)
  rcases h with ha|hb
  · apply squeeze_zero_norm (fun q => ?_) (by simpa using ha.abs)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (pos q)]
    exact div_le_self (abs_nonneg _) (hs q)
  obtain ⟨t,ht,eq⟩ := factorRatio hb
  have h0 := (ht.sub_const 1).abs
  rw [sub_self,abs_zero] at h0
  apply squeeze_zero_norm' _ h0
  filter_upwards [eq] with q hq
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pos q),hq,← mul_sub_one,abs_mul,div_le_iff₀ (pos q),
    mul_comm |x q|]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)

def Factored (p : Plane → XY) (W : Plane → ℝ) (T : Tests) : Prop :=
  ∀ U : Ultrafilter Plane,
    let L := (U : Filter Plane) ×ˢ 𝓝 (0 : XY)
    ∃ (g b : Plane → XY → XY) (d : Plane → XY → Der)
      (J lambda : Plane → ℝ) (a : ℝ),
      (∀ᶠ q in L, b q.1 (g q.1 q.2) = q.2 ∧ HasFDerivAt (g q.1) (d q.1 q.2) q.2 ∧
        J q.1 ≠ 0 ∧ W q.1 = |J q.1| * lambda q.1) ∧
      Tendsto (fun q => lambda q.1) L (𝓝 a) ∧
      factorLimit L (fun q => J q.1) (fun q => (d q.1 q.2).det) ∧
      ∀ i, let x (q : Param) := T i (p q.1)
           let y (q : Param) := T i (g q.1 q.2)
           Tendsto (fun q => y q - x q) L (𝓝 0) ∨ factorLimit L x y

theorem localOfFactored {p : Plane → XY} {W : Plane → ℝ} {T : Tests}
    (H : Factored p W T) : Local p W T := by
  intro U L
  obtain ⟨g,b,d,J,l,a,reg,scale,det,r⟩ := H U
  obtain ⟨t,ht,eq⟩ := factorRatio det
  have nz := ht.eventually_ne one_ne_zero
  refine ⟨g,b,d,a,?_,?_,fun i => normalizeReading (r i)⟩
  · filter_upwards [reg,eq,nz] with q h e ne
    exact ⟨h.1,h.2.1,e.symm ▸ mul_ne_zero h.2.2.1 ne⟩
  have v := scale.div ht.abs (by norm_num)
  rw [abs_one,div_one] at v
  apply v.congr'
  filter_upwards [reg,eq] with q h e
  rw [h.2.2.2,e,abs_mul,mul_div_mul_left _ _ (abs_pos.mpr h.2.2.1).ne']
  rfl

end R27Plane65
end

noncomputable section
namespace R27Plane65
open Area58 Faces59 Shears57 Filter Row27
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped Topology Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
variable {f : BinaryPolynomial} {G : Lattice} {a b : ℝ} {U : Ulim}

/-- The centre of a relative neighbourhood may have either sign. -/
theorem relative {V : Set XY} (hv : V ∈ 𝓝 ((1,1) : XY)) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/2 ∧ ∀ x y u v : ℝ, x ≠ 0 → y ≠ 0 →
      |u-x| ≤ e*|x| → |v-y| ≤ e*|y| →
      ∃ l ∈ V, (u,v) = (x*l.1,y*l.2) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hv
  let e := min (r/2) (1/2)
  have small : e < r := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨e,by unfold e; positivity,min_le_right _ _,fun x y u v hx hy hu hv' =>
    ⟨(u/x,v/y),h ?_,by simp [mul_div_cancel₀ _ hx,mul_div_cancel₀ _ hy]⟩⟩
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,
    div_sub_one hx,div_sub_one hy,abs_div,abs_div]
  exact ⟨((div_le_iff₀ (abs_pos.mpr hx)).mpr hu).trans_lt small,
    ((div_le_iff₀ (abs_pos.mpr hy)).mpr hv').trans_lt small⟩

theorem low {x y e N : ℝ} (hn : 2 ≤ N) (hx : |x| ≤ N/2)
    (he : 0 ≤ e) (hs : e ≤ 1) (h : |y-x| ≤ e*scaleOf x) : |y| ≤ N := by
  have le : scaleOf x ≤ N/2 := max_le (by linarith) hx
  linarith [abs_sub_abs_le_abs_sub y x,(mul_le_mul_of_nonneg_left le he).trans
    (mul_le_of_le_one_left (by linarith : 0 ≤ N/2) hs)]

theorem recover {e x y u v : ℝ} (he : 0 < e) (hs : e ≤ 1/2) (hy : 1 ≤ |y|)
    (Y : |v-y| ≤ e*scaleOf y) (P : |u*v-x*y| ≤ e*scaleOf (x*y)) :
    |u-x| ≤ 4*e*scaleOf x ∧ |v-y| ≤ 4*e*scaleOf y := by
  have hY : |v-y| ≤ e*|y| := by simpa [scaleOf,max_eq_right hy] using Y
  have h : |y| ≤ 2*|v| := (halfError (hY.trans (by nlinarith))).1
  have sx : |x| ≤ scaleOf x := le_max_right _ _
  have hp : scaleOf (x*y) ≤ scaleOf x * |y| := by
    rw [scaleOf,abs_mul]
    exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hy)
      (mul_le_mul_of_nonneg_right sx (abs_nonneg _))
  have a : |(u-x)*v| ≤ e*(scaleOf x*|y|) + scaleOf x*(e*|y|) := by
    rw [show (u-x)*v = (u*v-x*y) - x*(v-y) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (P.trans (mul_le_mul_of_nonneg_left hp he.le))
      (mul_le_mul sx hY (abs_nonneg _) ((abs_nonneg x).trans sx))
  rw [abs_mul] at a
  constructor
  · apply (mul_le_mul_iff_left₀ (by linarith : 0 < |v|)).mp
    nlinarith only [a,mul_le_mul_of_nonneg_left h
      (mul_nonneg he.le ((abs_nonneg x).trans sx))]
  exact Y.trans (mul_le_mul_of_nonneg_right (by linarith)
    (zero_le_one.trans (le_max_left _ _)))

theorem translatedBound {x r : ℝ} (h : 1/2 ≤ |x-r|) :
    scaleOf x ≤ (2+2*|r|)*|x-r| := by
  have b := abs_add_le (x-r) r
  rw [sub_add_cancel] at b
  apply max_le <;> nlinarith [abs_nonneg r]

/-- A shifted map has exactly the same derivative and determinant. -/
theorem translate {W c : ℝ} {S T : Set XY} (d : XY) (P : Patch W c S)
    (h : ∀ x ∈ S, x-d ∈ T) : Nonempty (Patch W c T) :=
  ⟨{ P with
    g := fun x => P.g x - d
    diff := fun x hx => (P.diff x hx).sub_const d
    inj := fun _ hx _ hy eq => P.inj hx hy (sub_left_inj.mp eq)
    inside := fun _ hx => h _ (P.inside hx) }⟩

def axesTests (F : XY → ℝ) : Tests := ![Prod.fst,Prod.snd,F]
def productTests (F : XY → ℝ) : Tests := ![fun x => x.1*x.2,Prod.snd,F]

/- The inner frame may be on a further modification. It must lie over
the outer surface, preserve its plane and retain the level whenever it is squarefree. -/
open CategoryTheory AlgebraicGeometry in
def Above (Y : Seat59.Fixed f) (s : Surface f) : Prop :=
  (Squarefree (f - (Y.r : BinaryPolynomial)) → s.r = Y.r) ∧ ∃ π : s.X ⟶ Y.G.X, s.ι ≫ π = Y.G.base.ι ∧ π ≫ Y.G.π = s.π

def Supply (Y : Seat59.Fixed f) (p : Plane → XY) (T : Tests) : Prop :=
  ∃ (s : Surface f) (F : LogFrame s), Above Y s ∧ Local p (weight F) T

def plain (P : BinaryPolynomial) (q : XY) := readAt P q.1 q.2
def pair (B : PairData) (q : XY) : XY :=
  (q.1-B.c*q.2-B.r,q.1-B.c'*q.2-B.t)
def unshift (B : PairData) : PairData := {B with r := 0,t := 0}

def slopes (B : PairData) : Germs60.Slopes := by
  let m := B.int.choose
  let i := B.tr.choose
  let j := B.nm.choose
  have hm : B.H = (m:ℝ) := B.int.choose_spec
  have hi : B.H*(B.c+B.c') = (i:ℝ) := B.tr.choose_spec
  have hj : B.H*(B.c*B.c') = (j:ℝ) := B.nm.choose_spec
  refine ⟨B.c,B.c', (i:ℚ)/m, (j:ℚ)/m, ?_,?_,B.ic,B.ne⟩
  · push_cast
    rw [← hm,eq_div_iff B.hh.ne',mul_comm,hi]
  push_cast
  rw [← hm,eq_div_iff B.hh.ne',mul_comm,hj]

def undo (B : PairData) (q : XY) : XY :=
  ((slopes B).xx (q.1+B.r) (q.2+B.t),(slopes B).yy (q.1+B.r) (q.2+B.t))

theorem left (B : PairData) (q : XY) : undo B (pair B q) = q := by
  simp only [undo,pair,sub_add_cancel]
  exact Prod.ext ((slopes B).back q.1 q.2).1 ((slopes B).back q.1 q.2).2

theorem right (B : PairData) (q : XY) : pair B (undo B q) = q := by
  obtain ⟨a,b⟩ := (slopes B).forward (q.1+B.r) (q.2+B.t)
  exact Prod.ext ((congrArg (· - B.r) a).trans (add_sub_cancel_right _ _))
    ((congrArg (· - B.t) b).trans (add_sub_cancel_right _ _))

/-- The two generators are independent over ℝ on the entire rational mesh. -/
theorem mesh (G : Lattice) {P Q : RealForm}
    (h : ∀ z, MvPolynomial.eval ![(G.p z).1,(G.p z).2] P =
      MvPolynomial.eval ![(G.p z).1,(G.p z).2] Q) : P = Q := by
  let o := G.p (0,0)
  let a : Fin 2 → ℝ := ![o.1,o.2]
  let r (i : Fin 2) (k : ℤ) := a i + G.L*(k:ℝ)
  have inf (i) : (Set.range (r i)).Infinite := by
    apply Set.infinite_range_of_injective
    intro j k eq
    have nz : (G.L:ℝ) ≠ 0 := by exact_mod_cast G.hl.ne'
    exact Int.cast_injective (mul_left_cancel₀ nz (add_left_cancel eq))
  refine MvPolynomial.funext_set (fun i => Set.range (r i)) inf ?_
  intro x hx
  obtain ⟨j,hj⟩ := hx 0 (Set.mem_univ _)
  obtain ⟨k,hk⟩ := hx 1 (Set.mem_univ _)
  obtain ⟨z,hz⟩ := (G.mesh o (Set.mem_range_self _)).2.2 j k
  have e : ![(G.p z).1,(G.p z).2] = x := by
    rw [hz]
    funext i
    fin_cases i
    · exact hj
    exact hk
  rw [← e]
  exact h z

theorem fromMesh (G : Lattice) (P : BinaryPolynomial) (A D : RealForm)
    (S : Finset Idx) (c : Idx → ℝ)
    (h : ∀ z, poly S c (MvPolynomial.eval ![(G.p z).1,(G.p z).2] A)
      (MvPolynomial.eval ![(G.p z).1,(G.p z).2] D) = plain P (G.p z)) (q : XY) :
    poly S c (MvPolynomial.eval ![q.1,q.2] A) (MvPolynomial.eval ![q.1,q.2] D) = plain P q := by
  let R : RealForm := ∑ i ∈ S, MvPolynomial.C (c i) * A^i.1 * D^i.2
  have ev (x : XY) : MvPolynomial.eval ![x.1,x.2] R =
      poly S c (MvPolynomial.eval ![x.1,x.2] A) (MvPolynomial.eval ![x.1,x.2] D) := by
    simp [R,poly,term]
  have eq : R = liftRat P := mesh G fun z => (ev _).trans (h z)
  rw [← ev,eq]
  rfl

theorem plainIdentity {P : BinaryPolynomial} (rep : Represents f G P)
    {E : Edge a b} (ev : E.Evaluates f G) (q : XY) :
    poly E.S E.c q.1 q.2 = plain P q := by
  simpa using fromMesh G P (MvPolynomial.X 0) (MvPolynomial.X 1) E.S E.c
    (by intro z; simpa [plain] using (ev z).trans (rep z).symm) q

theorem pairIdentity {P : BinaryPolynomial} (rep : Represents f G P) (B : PairData)
    (S : Finset Idx) (c : Idx → ℝ)
    (ev : ∀ z, poly S c (B.u G z) (B.v G z) = level f z) (q : XY) :
    poly S c (pair B q).1 (pair B q).2 = plain P q := by
  let l (a r : ℝ) : RealForm := MvPolynomial.X 0 - MvPolynomial.C a * MvPolynomial.X 1 -
    MvPolynomial.C r
  simpa [l,pair] using fromMesh G P (l B.c B.r) (l B.c' B.t) S c
    (by intro z; simpa [l,PairData.u,PairData.v,plain] using (ev z).trans (rep z).symm) q

/-- Only two kinds of local family. The linear pair with arbitrary
real translations will be recovered from the product for zero shift. -/
def Families (Y : Seat59.Fixed f) (G : Lattice) (P : BinaryPolynomial) : Prop :=
  Supply Y G.p (axesTests (plain P)) ∧
    ∀ B : PairData, B.t = 0 → IsAlgebraic ℚ B.r →
      Supply Y (pair B ∘ G.p) (productTests (plain P ∘ undo B))

theorem weightNN {s : Surface f} (F : LogFrame s) (z : Plane) : 0 ≤ weight F z :=
  mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

theorem planeField {P : BinaryPolynomial} {Y : Seat59.Fixed f} (rep : Represents f G P)
    (data : Supply Y G.p (axesTests (plain P))) (E : Edge a b) (ev : E.Evaluates f G)
    (F : Focus f G a b U) (hb : 0 < b) (ord : b ≤ a) : E.Frames f (xAt G) (yAt G) U := by
  intro V hv
  obtain ⟨s,A,_,loc⟩ := data
  obtain ⟨e,he,hs,small⟩ := relative hv
  obtain ⟨c,hc,h⟩ := uniform loc (weightNN A) he
  obtain ⟨hx,hy⟩ := F.rates (hb.trans_le ord) hb
  refine ⟨s,A,c,hc,?_⟩
  filter_upwards [F.size,F.top.eventually (eventually_ge_atTop 2),
    (hx.large F.top (hb.trans_le ord)).eventually (eventually_ge_atTop 1),
    (hy.large F.top hb).eventually (eventually_ge_atTop 1)] with p hp hn xp yp
  obtain ⟨R⟩ := h p.2
  refine ⟨{R with inside := ?_}⟩
  intro q hq
  have hu := R.inside hq
  have x : |(R.g q).1-xAt G p| ≤ e*scaleOf (xAt G p) := hu 0
  have y : |(R.g q).2-yAt G p| ≤ e*scaleOf (yAt G p) := hu 1
  rw [scaleOf,max_eq_right xp] at x
  rw [scaleOf,max_eq_right yp] at y
  refine ⟨?_,small _ _ _ _ (abs_pos.mp (zero_lt_one.trans_le xp))
    (abs_pos.mp (zero_lt_one.trans_le yp)) x y⟩
  rw [plainIdentity rep ev]
  apply low hn hp he.le (by linarith : e ≤ 1)
  have z : plain P (G.p p.2) = valAt f p := rep p.2
  rw [← z]
  exact hu 2

theorem productField {P : BinaryPolynomial} {Y : Seat59.Fixed f} (rep : Represents f G P)
    (data : Families Y G P) : ProductPatches f G := by
  intro B S k ht hr ev
  obtain ⟨s,A,_,loc⟩ := data.2 B ht hr
  obtain ⟨c,hc,h⟩ := uniform loc (weightNN A) (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨s,A,c,2,hc,fun N hn z hz hv hp => ?_⟩
  obtain ⟨R⟩ := h z
  refine ⟨{R with inside := ?_}⟩
  intro q hq
  have u := R.inside hq
  let w := R.g q
  have y : |w.2 - B.v G z| ≤ 1/2 * scaleOf (B.v G z) := u 1
  have x : |w.1*w.2 - B.u G z*B.v G z| ≤ 1/2 * scaleOf (B.u G z*B.v G z) := u 0
  rw [scaleOf,max_eq_right (by linarith : 1 ≤ |B.v G z|)] at y
  rw [scaleOf,max_eq_right (by linarith : 1 ≤ |B.u G z*B.v G z|)] at x
  refine ⟨by change |w.2 - B.v G z| ≤ _; linarith,
    by change |w.1*w.2 - B.u G z*B.v G z| ≤ _; linarith,?_⟩
  have eq := pairIdentity rep B S k ev (undo B w)
  rw [right] at eq
  change |poly S k w.1 w.2| ≤ N
  rw [eq]
  apply low hn hz (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have idz : plain P (G.p z) = level f z := rep z
  rw [← idz,← left B (G.p z)]
  exact u 2

theorem rebase {e δ x u r M : ℝ} (he : 0 < e) (hs : 4*e*M ≤ δ)
    (hm : 2+2*|r| ≤ M) (hx : 1/2 ≤ |x-r|) (h : |u-x| ≤ 4*e*scaleOf x) :
    |(u-r)-(x-r)| ≤ δ*|x-r| := by
  rw [sub_sub_sub_cancel_right]
  apply h.trans
  calc
    _ ≤ 4*e*(M*|x-r|) := mul_le_mul_of_nonneg_left
      ((translatedBound hx).trans (mul_le_mul_of_nonneg_right hm (abs_nonneg _))) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

/-- Arbitrary real offsets do not require a resolution over the field of
the offsets. Only the product at r=t=0 enters this implication. -/
theorem conjugateField {P : BinaryPolynomial} {Y : Seat59.Fixed f}
    (rep : Represents f G P) (B : PairData)
    (loc : Supply Y (pair (unshift B) ∘ G.p) (productTests (plain P ∘ undo (unshift B))))
    {d : ℝ} (E : Edge d b)
    (ev : ∀ z, poly E.S E.c (B.u G z) (B.v G z) = level f z)
    (F : Focus f G a b U) (hb : 1 ≤ b) (v : Rate U (second B G) b)
    (u : 0 < d ∧ Rate U (first B G) d ∨ Tendsto (first B G) (U : Filter Point) (𝓝 1)) :
    E.Frames f (first B G) (second B G) U := by
  intro V hv
  obtain ⟨s,A,_,l⟩ := loc
  obtain ⟨δ,hd,_,small⟩ := relative hv
  let M := max (2+2*|B.r|) (2+2*|B.t|)
  have hm : 0 < M := by unfold M; positivity
  let e := min (1/2) (δ/(4*M))
  have he : 0 < e := by unfold e; positivity
  have h2 : e ≤ 1/2 := min_le_left _ _
  have hs : 4*e*M ≤ δ := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*M)).mp (show e ≤ δ/(4*M) from min_le_right _ _)
    linarith
  obtain ⟨c,hc,h⟩ := uniform l (weightNN A) he
  have live : ∀ᶠ p in (U : Filter Point), 1/2 ≤ |first B G p| := by
    rcases u with ⟨p,r⟩|t
    · exact (r.large F.top p).eventually (eventually_ge_atTop _)
    exact t.abs.eventually (le_mem_nhds (by norm_num))
  let C := unshift B
  refine ⟨s,A,c,hc,?_⟩
  filter_upwards [F.size,F.top.eventually (eventually_ge_atTop 2),live,
    (v.large F.top (by linarith)).eventually (eventually_ge_atTop (1+|B.t|))] with p lev hn xp yp
  let o := pair C (G.p p.2)
  have x0 (q : XY) : (pair C q).1 - B.r = (pair B q).1 := by simp [C,unshift,pair]
  have y0 (q : XY) : (pair C q).2 - B.t = (pair B q).2 := by simp [C,unshift,pair]
  have x : o.1-B.r = first B G p := x0 _
  have y : o.2-B.t = second B G p := y0 _
  rw [← x] at xp
  rw [← y] at yp
  have oy : 1 ≤ |o.2| := by linarith [abs_sub o.2 B.t]
  have yp' : 1/2 ≤ |o.2-B.t| := by linarith [abs_nonneg B.t]
  obtain ⟨R⟩ := h p.2
  apply translate (B.r,B.t) R
  intro q hq
  have byx := recover he h2 oy (u := q.1) (v := q.2) (x := o.1) (hq 1) (hq 0)
  constructor
  · have eq : pair B (undo C q) = q-(B.r,B.t) := by
      apply Prod.ext
      · rw [← x0, right]
        rfl
      · rw [← y0, right]
        rfl
    have val := pairIdentity rep B E.S E.c ev (undo C q)
    rw [eq] at val
    rw [val]
    apply low hn lev he.le (by linarith : e ≤ 1)
    have idz : plain P (G.p p.2) = valAt f p := rep p.2
    rw [← idz,← left C (G.p p.2)]
    exact hq 2
  rw [← x,← y]
  exact small _ _ _ _ (abs_pos.mp (by linarith : 0 < |o.1-B.r|))
    (abs_pos.mp (by linarith : 0 < |o.2-B.t|))
    (rebase he hs (le_max_left _ _) xp byx.1) (rebase he hs (le_max_right _ _) yp' byx.2)

theorem chartData {P : BinaryPolynomial} {Y : Seat59.Fixed f}
    (rep : Represents f G P) (data : Families Y G P) : ChartData f G where
  plane E ev h hb ord := planeField rep data.1 E ev h hb ord
  conjugate B E ev h hb v u := conjugateField rep B
    (data.2 (unshift B) rfl (isAlgebraic_zero)) E ev h hb v u
  product := productField rep data

end R27Plane65
end

/-! One linear denominator at every boundary place, in every power.
No asymptotic rank premise is needed. -/
noncomputable section
namespace R27Plane65
open Seat58 Seat59 MvPolynomial
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped Classical
set_option maxHeartbeats 2000000
abbrev Bideg (k : ℕ) := restrictTotalDegree (Fin 2) ℚ k
variable {f : BinaryPolynomial} (Y : Fixed f)

theorem oldBound (j : ℕ) : Y.adj.W j ≤ Bideg (Y.adj.D*j) := by
  intro P h
  apply (mem_restrictTotalDegree _ _ _).mpr
  by_cases hp : P = 0
  · simp [hp]
  let p := Y.D.v Y.D.old
  have h' : inc P * (Y.C.a Y.D.old)^j ∈ p.R := (Y.adj.regular j P).mp h Y.D.old
  have h0 := (p.regular _).mp h' |>.resolve_left
    (mul_ne_zero (inc_ne hp) (pow_ne_zero j Y.C.old))
  rw [p.product (inc_ne hp) (pow_ne_zero _ Y.C.old),show p.v (inc P) = _ from
    Y.D.degree P hp,p.power Y.C.old] at h0
  have h1 := mul_le_mul_of_nonneg_left (Int.self_le_toNat (p.v (Y.C.a Y.D.old)))
    (Int.natCast_nonneg j)
  change P.totalDegree ≤ (p.v (Y.C.a Y.D.old)).toNat*j
  rw [mul_comm]
  omega

theorem linearDenominator (D : Boundary) :
    ∃ d : BinaryPolynomial, d ≠ 0 ∧ d.totalDegree ≤ 1 ∧
      ∀ i, (inc d)⁻¹ ∈ (D.v i).R ∧ ∀ k, inc (X k) / inc d ∈ (D.v i).R := by
  let _ := D.fin
  let g : Option (Fin 2) → BinaryPolynomial
    | none => 1
    | some k => X k
  have hg (i) : g i ≠ 0 := by cases i with
    | none => exact one_ne_zero
    | some k => exact X_ne_zero k
  have h1 (i) : g i ∈ Bideg 1 := by
    apply (mem_restrictTotalDegree _ _ _).mpr
    cases i <;> simp [g]
  let m (i : D.I) := Finset.univ.inf' Finset.univ_nonempty (fun a => (D.v i).v (inc (g a)))
  let V (i : D.I) := ((D.v i).above (m i)).comap (Bideg 1).subtype
  have proper (i) : V i ≠ ⊤ := by
    obtain ⟨a,_,e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a => (D.v i).v (inc (g a)))
    intro he
    have h : (⟨g a,h1 a⟩ : Bideg 1) ∈ V i := by rw [he]; trivial
    exact (show m i = _ from e).not_lt (Or.resolve_left
      (show g a ∈ (D.v i).above (m i) from h) (hg a))
  obtain ⟨d,hd⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V proper
  have ne : d.val ≠ 0 := fun e => hd D.old (Or.inl e)
  have quot (i) (a) : inc (g a) / inc d.val ∈ (D.v i).R := by
    apply ((D.v i).quotient (inc_ne (hg a)) (inc_ne ne)).mpr
    exact (le_of_not_gt (fun h => hd i (Or.inr h))).trans
      (Finset.inf'_le _ (Finset.mem_univ a))
  exact ⟨d.val,ne,(mem_restrictTotalDegree _ _ _).mp d.property,fun i =>
    ⟨by simpa [g] using quot i none,fun k => quot i (some k)⟩⟩

def diagonal (k : ℕ) : Set (Fin 2 →₀ ℕ) := {d | d.sum (fun _ e => e) ≤ k}

theorem diagBound {k : ℕ} (d : diagonal k) : d.val 0 + d.val 1 ≤ k := by
  have h : d.val.sum (fun _ e => e) ≤ k := d.property
  rwa [Finsupp.sum_fintype _ _ (by intros; rfl),Fin.sum_univ_two] at h

theorem diagFinite (k : ℕ) : Finite (diagonal k) := by
  let t (d : diagonal k) : Fin (k+1) × Fin (k+1) :=
    (⟨d.val 0,by have := diagBound d; omega⟩,⟨d.val 1,by have := diagBound d; omega⟩)
  apply Finite.of_injective t
  intro x y e
  apply Subtype.ext
  ext i
  fin_cases i
  · exact congrArg (fun z => z.1.val) e
  exact congrArg (fun z => z.2.val) e

theorem rankZero : Module.finrank ℚ (Bideg 0) = 1 := by
  let _ := diagFinite 0
  let _ := Fintype.ofFinite (diagonal 0)
  let e : diagonal 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0,by simp [diagonal]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        have := diagBound x
        ext i
        fin_cases i
        · change 0 = x.val 0
          omega
        change 0 = x.val 1
        omega
      right_inv := fun _ => rfl }
  exact (Module.finrank_eq_card_basis (basisRestrictSupport ℚ (diagonal 0))).trans
    ((Fintype.card_congr e).trans (by simp))

/-- Filter the monomials by total degree. Only the new diagonal costs rank. -/
theorem rankStep (k : ℕ) :
    Module.finrank ℚ (Bideg (k+1)) ≤ Module.finrank ℚ (Bideg k) + (k+2) := by
  let _ := diagFinite k
  let _ := diagFinite (k+1)
  let _ := Fintype.ofFinite (diagonal k)
  let _ := Fintype.ofFinite (diagonal (k+1))
  let t (d : diagonal (k+1)) : (diagonal k) ⊕ Fin (k+2) :=
    if h : d.val 0 + d.val 1 ≤ k then .inl ⟨d.val,by
      change d.val.sum (fun _ e => e) ≤ k
      rwa [Finsupp.sum_fintype _ _ (by intros; rfl),Fin.sum_univ_two]⟩
    else .inr ⟨d.val 0,by have := diagBound d; omega⟩
  have inj : Function.Injective t := by
    intro x y h
    unfold t at h
    split at h <;> split at h
    · exact Subtype.ext (congrArg (fun z : diagonal k => z.val) (Sum.inl.inj h))
    · contradiction
    · contradiction
    have f : x.val 0 = y.val 0 := congrArg Fin.val (Sum.inr.inj h)
    have bx := diagBound x
    have byy := diagBound y
    apply Subtype.ext
    ext i
    fin_cases i
    · exact f
    change x.val 1 = y.val 1
    omega
  have a := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_sum,Fintype.card_fin] at a
  exact (Module.finrank_eq_card_basis (basisRestrictSupport ℚ (diagonal (k+1)))).trans_le
    (a.trans_eq (congrArg (· + (k+2))
      (Module.finrank_eq_card_basis (basisRestrictSupport ℚ (diagonal k))).symm))

theorem extract {W : Submodule ℚ BinaryPolynomial} {k : ℕ} {d : BinaryPolynomial}
    (bd : W ≤ Bideg k) (hd : d.totalDegree ≤ 1)
    (large : k+1 < Module.finrank ℚ W) :
    ∃ Q : BinaryPolynomial, Q ≠ 0 ∧ d*Q ∈ W := by
  cases k with
  | zero =>
    have le := Submodule.finrank_mono bd
    rw [rankZero] at le
    omega
  | succ k =>
    let F := W.subtype.coprod ((LinearMap.mulLeft ℚ d).comp (Bideg k).subtype)
    have inside (x : W × Bideg k) : F x ∈ Bideg (k+1) := by
      refine (Bideg (k+1)).add_mem (bd x.1.property) ?_
      change d*x.2.val ∈ Bideg (k+1)
      apply (mem_restrictTotalDegree _ _ _).mpr
      exact (totalDegree_mul _ _).trans ((Nat.add_le_add hd
        ((mem_restrictTotalDegree _ _ _).mp x.2.property)).trans_eq (Nat.add_comm ..))
    let T := F.codRestrict _ inside
    let _ : Module.Finite ℚ W := Module.Finite.of_injective (Submodule.inclusion bd)
      (Submodule.inclusion_injective bd)
    by_contra! no
    have inj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      rintro ⟨P,Q⟩ h
      have eq : P.val + d * Q.val = 0 := congrArg Subtype.val h
      have he := eq_neg_of_add_eq_zero_left eq
      have hz : Q.val = 0 := by
        by_contra hn
        apply no Q.val hn
        rw [← neg_neg (d*Q.val),← he]
        exact W.neg_mem P.property
      rw [hz,mul_zero,neg_zero] at he
      exact Prod.ext (Subtype.ext he) (Subtype.ext hz)
    have l := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod] at l
    have l2 : Module.finrank ℚ W + Module.finrank ℚ (Bideg k) ≤ Module.finrank ℚ (Bideg k) + (k+2) := l.trans (rankStep k)
    omega

theorem atPower {j : ℕ} (large : Y.adj.D*j + 1 < Module.finrank ℚ (Y.adj.W j)) :
    ∃ Q : BinaryPolynomial, Q ≠ 0 ∧ Q ∈ Y.adj.W j ∧ ∀ i, Q * X i ∈ Y.adj.W j := by
  obtain ⟨d,hd,h1,q⟩ := linearDenominator Y.D
  obtain ⟨Q,nz,m⟩ := extract (oldBound Y j) h1 large
  have reg (g : BinaryPolynomial) (h : ∀ i, inc g / inc d ∈ (Y.D.v i).R) :
      Q*g ∈ Y.adj.W j := by
    apply (Y.adj.regular _ _).mpr
    intro i
    have u := (Y.adj.R i).mul_mem (h i) ((Y.adj.regular _ _).mp m i)
    rwa [map_mul,mul_assoc,← mul_assoc,div_mul_cancel₀ _ (inc_ne hd),← mul_assoc,
      mul_comm (inc g),← map_mul] at u
  exact ⟨Q,nz,by simpa using reg 1 (fun i => by simpa using (q i).1),
    fun i => reg _ (fun a => (q a).2 i)⟩

theorem ceiling (small : ¬Y.big) (j : ℕ) :
    Module.finrank ℚ (Y.adj.W j) ≤ Y.adj.D*j + 1 := by
  by_contra! h
  by_cases e : j = 0
  · subst j
    have le := Submodule.finrank_mono (oldBound Y 0)
    rw [Nat.mul_zero,rankZero] at le
    simp at h
    omega
  exact small (Y.growth.mpr ⟨j,Nat.pos_of_ne_zero e,atPower Y h⟩)

theorem sections {j : ℕ} (hj : 0 < j)
    (large : Y.adj.D*j + 1 < Module.finrank ℚ (Y.adj.W j)) :
    R27Marked61.Sections Y := by
  obtain ⟨Q,hq,mem,h⟩ := atPower Y large
  refine Or.inr ⟨j,Q,fun i => Q*X i,hj,hq,mem,h,?_⟩
  have eq : (fun i : Fin 2 => R27Pencil59.inc (Q*X i) / R27Pencil59.inc Q) =
      (fun i => R27Pencil59.inc (X i)) := by
    funext i
    rw [map_mul,mul_div_cancel_left₀ _ (R27Pencil59.inc_injective.ne hq |>.trans_eq (map_zero _))]
  rw [eq]
  exact (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ BinaryPolynomial R27Pencil59.K) R27Pencil59.inc_injective
end R27Plane65
end

noncomputable section
namespace R27Plane65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta R27Terminal63 R27Canonical64
open R27Pencil59 R27Classification58 R27Fibre60 R27Marked61 R27Smooth62 Row27 Seat54
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
variable {f : BinaryPolynomial}

/-- Any representative can be used. The real identity on every chart
will be forced by the lattice mesh. -/
def RealModels (Y : Seat59.Fixed f) : Prop :=
  ∀ G, Area58.reach G → ∃ Q, Faces59.Represents f G Q ∧ Families Y G Q

theorem bigBranch (Y : Seat59.Fixed f) (h : Y.big)
    (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (ns : ¬SingleParameter Set.univ (Row27.value (liftRat f))) (np : ¬ParityLevels f)
    (charts : RealModels Y) :
    Area58.Coordinates (Y.surface h) ∧ Area58.LocalFaces f ∧
    ∀ G, Area58.reach G → Faces59.ChartData f G := by
  have all (G) (hg : Area58.reach G) : Faces59.ChartData f G := by
    obtain ⟨Q,hQ,d⟩ := charts G hg
    exact chartData hQ d
  exact ⟨Y.coordinates h,Faces59.localFaces hf ns np all
    Germs60.doubleCusp Germs60.quadraticChange,all⟩

def Low (Y : Seat59.Fixed f) : Prop :=
  ∀ j : ℕ, Module.finrank ℚ (Y.adj.W j) ≤ Y.adj.D*j + 1

theorem dichotomy (Y : Seat59.Fixed f) : Low Y ∨ Sections Y := by
  by_cases t : Low Y
  · exact Or.inl t
  unfold Low at t
  push Not at t
  obtain ⟨j,m⟩ := t
  have hj : 0 < j := by
    by_contra! bad
    have e : j = 0 := by omega
    subst j
    have le := Submodule.finrank_mono (oldBound Y 0)
    rw [Nat.mul_zero,rankZero] at le
    simp at m
    omega
  exact Or.inr (sections Y hj m)

/-- A power on the same terminal. The new level and all proofs of
admissibility are chosen together. No new surface or new pencil is selected. -/
def OnePower {T : Blowup60.Tower f} (z : Reached T) : Prop :=
  ∃ (r : ℕ) (_ : ∀ i, r ∉ z.t.bad i) (h : f - r ≠ 0)
    (u : ∀ i, (Seat58.inc (f-r))⁻¹ ∈ (z.t.D.v i).R)
    (C : Seat59.Charts z.y.G z.t.D f r) (j : ℕ),
    let A : Seat59.Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
    0 < j ∧ A.adj.D*j + 1 < Module.finrank ℚ (A.adj.W j) ∧ RealModels A

theorem saveAtPower {T : Blowup60.Tower f} (z : Reached T)
    (cap : Capture) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (ns : ¬SingleParameter Set.univ (Row27.value (liftRat f))) (np : ¬ParityLevels f)
    (power : OnePower z) : Saving f := by
  obtain ⟨r,_,h,u,C,j,hj,m,models⟩ := power
  let A : Seat59.Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
  have b := A.growth.mpr ⟨j,hj,atPower A m⟩
  have all (G) (hg : Area58.reach G) : Faces59.ChartData f G := by
    obtain ⟨Q,hQ,d⟩ := models G hg
    exact chartData hQ d
  exact Area58.hyperbolic cap hf ns (A.surface b) (A.coordinates b)
    (Faces59.localFaces hf ns np all Germs60.doubleCusp Germs60.quadraticChange)

def Remaining (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    (∀ h : Y.big, Area58.LogFrame (Y.surface h) → RealModels Y) ∧
    (¬Y.big → Low Y → OnePower z)

theorem planes (tails : Tails) (work : Remaining tails) :
    R27Smooth62.PlaneWork target (planeT further (endGoal tails)) := by
  intro cap g hf ns ng np nb nm z Y P cl gi cmp sm
  obtain ⟨models,small⟩ := work cap g hf ns ng np nb nm cl gi cmp sm
  exact ⟨fun h F => (bigBranch Y h hf ns np (models h F)).2.2,
    fun no => Or.inr (saveAtPower z cap hf ns np (small no (ceiling Y no)))⟩

theorem geometry (tails : Tails) (work : Remaining tails) : Faces59.Geometry :=
  planeAdapter target (planeT further (endGoal tails)) (planes tails work)

theorem saving (tails : Tails) (work : Remaining tails) : RemainingCounts :=
  Faces59.counts (geometry tails work) Germs60.doubleCusp Germs60.quadraticChange

theorem application (tv : TVSpec) (tails : Tails)
    (sectors : R27Smooth62.SectorWork target (sectorT further (endGoal tails))) (work : Remaining tails) :
    PolynomialValues.Statement :=
  R27Canonical64.application tv tails sectors (planes tails work)
end R27Plane65
end
noncomputable section
namespace R27Plane65
open Area58 Filter Row27
open scoped Topology Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

/-! Static real charts. Only the infinity axes are active. The density
may vanish at the finite marked level. No Jacobian estimates, tangent
lifts, deformations, compactness radii or bounds are supplied. -/
def ax (i : Bool) (s : ℝ) := if i then s else 1
def shift (i : Bool) (u : ℝ) := if i then 1+u else 1
def diag (x : XY) : Der :=
  (x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
theorem diagDet (p : XY) : (diag p).det = p.1*p.2 := by
  change LinearMap.det (diag p).toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,diag]

structure Axes where
  i : Bool
  j : Bool
def Axes.a (I : Axes) (x : XY) : XY := (ax I.i x.1,ax I.j x.2)
def Axes.ok (I : Axes) (x : XY) : Prop := (I.a x).1 ≠ 0 ∧ (I.a x).2 ≠ 0
def Axes.step (I : Axes) (x h : XY) := x + diag (I.a x) h
def Axes.undo (I : Axes) (x y : XY) := ((y.1-x.1)/(I.a x).1,(y.2-x.2)/(I.a x).2)

variable {I : Axes} {w : XY} {L : Filter Param} {x y : Param → XY}
theorem axShift (i : Bool) (s u : ℝ) : ax i (s+ax i s*u) = ax i s*shift i u := by
  cases i <;> simp [ax,shift,mul_add]
theorem shiftLimit (i : Bool) {u : Param → ℝ} (h : Tendsto u L (𝓝 0)) :
    Tendsto (fun q => shift i (u q)) L (𝓝 1) := by
  cases i
  · exact tendsto_const_nhds
  simpa [shift] using h.const_add 1

theorem steps (I : Axes) (x h : XY) :
    I.a (I.step x h) = ((I.a x).1*shift I.i h.1,(I.a x).2*shift I.j h.2) := by
  simp [Axes.a,Axes.step,diag,axShift]

theorem stepLimit (I : Axes) {h : Param → XY}
    (X : Tendsto x L (𝓝 w)) (H : Tendsto h L (𝓝 0)) :
    Tendsto (fun q => I.step (x q) (h q)) L (𝓝 w) := by
  have a (i : Bool) {u : Param → ℝ} {r : ℝ} (hu : Tendsto u L (𝓝 r)) :
      Tendsto (fun q => ax i (u q)) L (𝓝 (ax i r)) := by
    cases i
    · exact tendsto_const_nhds
    exact hu
  have t := (X.fst_nhds.add ((a I.i X.fst_nhds).mul H.fst_nhds)).prodMk_nhds
    (X.snd_nhds.add ((a I.j X.snd_nhds).mul H.snd_nhds))
  simpa [Axes.step,Axes.a,diag] using! t

def AxisUnit (I : Axes) (w : XY) (F : XY → ℝ) : Prop :=
  ∃ (u : XY → ℝ) (m n : ℤ), ContinuousAt u w ∧ u w ≠ 0 ∧
    ∀ᶠ t in 𝓝 w, I.ok t → F t = u t * (I.a t).1^m * (I.a t).2^n
def Readable (I : Axes) (w : XY) (F : XY → ℝ) : Prop :=
  (∃ u : XY → ℝ, ContinuousAt u w ∧ ∀ᶠ t in 𝓝 w, I.ok t → F t = u t) ∨ AxisUnit I w F

theorem unitAlong {F : XY → ℝ} (h : AxisUnit I w F)
    (X : Tendsto x L (𝓝 w)) (Y : Tendsto y L (𝓝 w))
    (live : ∀ᶠ q in L, I.ok (x q) ∧ I.ok (y q))
    {a b : Param → ℝ} (A : Tendsto a L (𝓝 1)) (B : Tendsto b L (𝓝 1))
    (eq : ∀ q, I.a (y q) = ((I.a (x q)).1*a q,(I.a (x q)).2*b q))
    (r : Param → ℝ) :
    factorLimit L (fun q => F (x q)*r q) (fun q => F (y q)*r q) := by
  obtain ⟨u,m,n,c,nz,e⟩ := h
  have v := c.tendsto.comp X
  refine ⟨a,b,fun q => u (y q)/u (x q),m,n,A,B,?_,?_⟩
  · simpa [Function.comp_def,Pi.div_apply,div_self nz] using! (c.tendsto.comp Y).div v nz
  filter_upwards [X.eventually e,Y.eventually e,live,v.eventually_ne nz] with q ex ey ok ne
  change u (x q) ≠ 0 at ne
  rw [ex ok.1,ey ok.2,eq,Prod.fst,Prod.snd,mul_zpow,mul_zpow]
  field_simp

structure Window (p : Plane → XY) (W : Plane → ℝ) (T : Tests) where
  I : Axes
  w : XY
  g : XY → XY
  b : XY → XY
  d : XY → Der
  density : XY → ℝ
  cont : ContinuousAt density w
  inverse : ∀ᶠ t in 𝓝 w, I.ok t → b (g t) = t ∧ HasFDerivAt g (d t) t ∧ (d t).det ≠ 0
  jac : AxisUnit I w (fun t => (d t).det)
  reads : ∀ i, Readable I w (T i ∘ g)
  point : Plane → XY

namespace Window
variable {p : Plane → XY} {W : Plane → ℝ} {T : Tests} (A : Window p W T)
def good (z : Plane) :=
  A.I.ok (A.point z) ∧ A.g (A.point z) = p z ∧
  W z = |(A.d (A.point z)).det * ((A.I.a (A.point z)).1 * (A.I.a (A.point z)).2)| * A.density (A.point z)

theorem logDet (t x : XY) :
    ((A.d t).comp (diag (A.I.a x))).det = (A.d t).det * ((A.I.a x).1 * (A.I.a x).2) := by
  rw [← diagDet]
  exact LinearMap.det_comp (A.d t).toLinearMap (diag (A.I.a x)).toLinearMap

theorem undoStep {x : XY} (hx : A.I.ok x) (u : XY) : A.I.undo x (A.I.step x u) = u := by
  simp [Axes.undo,Axes.step,diag,mul_div_cancel_left₀ _ hx.1,mul_div_cancel_left₀ _ hx.2]
end Window

def Atlas (p : Plane → XY) (W : Plane → ℝ) (T : Tests) : Prop :=
  ∃ (C : Type) (_ : TopologicalSpace C) (_ : CompactSpace C) (lift : Plane → C),
    ∀ z : C, ∃ (A : Window p W T) (localCoord : C → XY),
      ContinuousAt localCoord z ∧ localCoord z = A.w ∧
      ∀ᶠ t in 𝓝 z, ∀ k, lift k = t → A.good k ∧ A.point k = localCoord t

theorem factoredOfAtlas {p : Plane → XY} {W : Plane → ℝ} {T : Tests}
    (atlas : Atlas p W T) : Factored p W T := by
  intro U L
  obtain ⟨C,tc,cc,lift,windows⟩ := atlas
  obtain ⟨z,_,hz⟩ := isCompact_univ.ultrafilter_le_nhds (Ultrafilter.map lift U) (by simp)
  rw [Ultrafilter.coe_map] at hz
  obtain ⟨A,f,hf,ef,localEq⟩ := windows z
  have up : Tendsto (fun q : Param => lift q.1) L (𝓝 z) :=
    (show Tendsto lift (U : Filter Plane) (𝓝 z) from hz).comp tendsto_fst
  let x (q : Param) := A.point q.1
  have g : ∀ᶠ q in L, A.good q.1 ∧ x q = f (lift q.1) :=
    (up.eventually localEq).mono fun q h => h q.1 rfl
  have X : Tendsto x L (𝓝 A.w) := by
    rw [← ef]
    exact (hf.tendsto.comp up).congr' (g.mono fun _ h => h.2.symm)
  let y (q : Param) := A.I.step (x q) q.2
  have H : Tendsto (fun q : Param => q.2) L (𝓝 0) := tendsto_snd
  have Y : Tendsto y L (𝓝 A.w) := stepLimit A.I X H
  let a (q : Param) := shift A.I.i q.2.1
  let b (q : Param) := shift A.I.j q.2.2
  have ta : Tendsto a L (𝓝 1) := shiftLimit A.I.i H.fst_nhds
  have tb : Tendsto b L (𝓝 1) := shiftLimit A.I.j H.snd_nhds
  have eq (q) : A.I.a (y q) = ((A.I.a (x q)).1*a q,(A.I.a (x q)).2*b q) := steps _ _ _
  have live : ∀ᶠ q in L, A.I.ok (x q) ∧ A.I.ok (y q) := by
    filter_upwards [g,ta.eventually_ne one_ne_zero,tb.eventually_ne one_ne_zero] with q hg ha hb
    have h : A.I.ok (x q) := hg.1.1
    refine ⟨h,?_⟩
    rw [Axes.ok,eq]
    exact ⟨mul_ne_zero h.1 ha,mul_ne_zero h.2 hb⟩
  let r (s : XY) := (A.I.a s).1 * (A.I.a s).2
  refine ⟨fun k h => A.g (A.I.step (A.point k) h),
    fun k t => A.I.undo (A.point k) (A.b t),
    fun k h => (A.d (A.I.step (A.point k) h)).comp (diag (A.I.a (A.point k))),
    fun k => (A.d (A.point k)).det * r (A.point k),fun k => A.density (A.point k),A.density A.w,
    ?_,A.cont.tendsto.comp X,?_,?_⟩
  · filter_upwards [g,live,X.eventually A.inverse,Y.eventually A.inverse] with q hg h vx vy
    obtain ⟨left,der,_⟩ := vy h.2
    refine ⟨?_,?_,mul_ne_zero (vx h.1).2.2 (mul_ne_zero h.1.1 h.1.2),hg.1.2.2⟩
    · change A.I.undo (x q) (A.b (A.g (y q))) = _
      rw [left]
      exact A.undoStep h.1 _
    exact der.comp q.2 (((diag (A.I.a (x q))).hasFDerivAt).const_add (x q))
  · simp only [Window.logDet]
    exact unitAlong A.jac X Y live ta tb eq (r ∘ x)
  intro i X₀ Y₀
  have ident : ∀ᶠ q in L, X₀ q = T i (A.g (x q)) :=
    g.mono fun q hg => (congrArg (T i) hg.1.2.1).symm
  rcases A.reads i with ⟨u,c,h⟩|unit
  · left
    have v := (c.tendsto.comp Y).sub (c.tendsto.comp X)
    rw [sub_self] at v
    apply v.congr'
    filter_upwards [live,ident,X.eventually h,Y.eventually h] with q ht e hx hy
    rw [e]
    exact congrArg₂ (· - ·) (hy ht.2).symm (hx ht.1).symm
  right
  obtain ⟨s,t,u,m,n,hs,ht,hu,e⟩ := unitAlong unit X Y live ta tb eq (fun _ => 1)
  refine ⟨s,t,u,m,n,hs,ht,hu,?_⟩
  filter_upwards [e,ident] with q v h
  rw [h]
  simp only [mul_one] at v
  exact v

end R27Plane65
end

noncomputable section
namespace R27Plane65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta R27Terminal63 R27Canonical64
open R27Pencil59 R27Classification58 R27Fibre60 R27Marked61 R27Smooth62 Row27 Seat54 Filter
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
variable {f : BinaryPolynomial}

def Static (Y : Seat59.Fixed f) (p : Plane → Area58.XY) (T : Tests) : Prop :=
  ∃ (s : Area58.Surface f) (F : Area58.LogFrame s), Above Y s ∧ Atlas p (Area58.weight F) T

theorem supplyOfStatic {Y : Seat59.Fixed f} {p : Plane → Area58.XY} {T : Tests}
    (h : Static Y p T) : Supply Y p T := by
  obtain ⟨s,F,ov,A⟩ := h
  exact ⟨s,F,ov,localOfFactored (factoredOfAtlas A)⟩

def ChartsAt (Y : Seat59.Fixed f) : Prop :=
  ∀ G, Area58.reach G → ∀ Q, Faces59.Represents f G Q →
    Static Y G.p (axesTests (plain Q)) ∧
      ∀ B : Area58.PairData, B.t = 0 → IsAlgebraic ℚ B.r →
        Static Y (pair B ∘ G.p) (productTests (plain Q ∘ undo B))

theorem modelsOfCharts {Y : Seat59.Fixed f} (c : ChartsAt Y) : RealModels Y := by
  intro G hg
  obtain ⟨Q,hQ⟩ := Faces59.reached f hg
  obtain ⟨p,q⟩ := c G hg Q hQ
  exact ⟨Q,hQ,supplyOfStatic p,fun B t r => supplyOfStatic (q B t r)⟩

theorem excess (Y : Seat59.Fixed f) (h : Y.big) :
    ∀ n : ℕ, ∃ j, n < j ∧ Y.adj.D*j + 1 < Module.finrank ℚ (Y.adj.W j) := by
  intro n
  obtain ⟨d,e,C,w⟩ := h
  have eq : d = 2 := by exact_mod_cast e.symm.trans Y.adj.dim
  subst d
  obtain ⟨j,hj,gt⟩ := (w.and_eventually (eventually_gt_atTop (max n (C*(Y.adj.D+1))))).exists
  rw [Y.adj.rank,pow_two] at hj
  obtain ⟨a,b⟩ := max_lt_iff.mp gt
  have pos : 0 < j := Nat.zero_le n |>.trans_lt a
  refine ⟨j,a,?_⟩
  by_contra! small
  have le : Module.finrank ℚ (Y.adj.W j) ≤ (Y.adj.D+1)*j := by
    rw [add_mul,one_mul]
    exact small.trans (Nat.add_le_add_left pos _)
  have v := hj.trans (Nat.mul_le_mul_left _ le)
  rw [← mul_assoc] at v
  exact (Nat.mul_lt_mul_of_pos_right b pos).not_ge v

theorem lowIff (Y : Seat59.Fixed f) : Low Y ↔ ¬Y.big := by
  refine ⟨fun l b => ?_,ceiling Y⟩
  obtain ⟨j,_,r⟩ := excess Y b 0
  exact r.not_ge (l j)

variable {T : Blowup60.Tower f}

/-- Bigness of the intrinsic log line on an unbounded set of levels.
This binder knows neither the three excluded sets nor a pole order bound. -/
def Cofinal (z : Reached T) : Prop :=
  ∃ᶠ r : ℕ in atTop, Big z.y.G.π (Seat59.logLine z.y.G f r) ∧
    ∀ h u C, ChartsAt (⟨z.y.G,z.t.D,r,h,u,C⟩ : Seat59.Fixed f)

theorem oneOfCofinal (z : Reached T) (w : Cofinal z) : OnePower z := by
  let _ := z.t.D.fin
  obtain ⟨N,hN⟩ := ((Set.finite_iUnion z.t.finite).union
    (Set.finite_iUnion (fun i => (z.t.D.v i).vertical f))).bddAbove
  obtain ⟨r,⟨big,charts⟩,gt⟩ := (w.and_eventually (eventually_gt_atTop N)).exists
  have a (i) : r ∉ z.t.bad i := fun t => gt.not_ge (hN (Or.inl (Set.mem_iUnion.mpr ⟨i,t⟩)))
  have m (i) : f-r ∉ (z.t.D.v i).above 0 :=
    fun t => gt.not_ge (hN (Or.inr (Set.mem_iUnion.mpr ⟨i,t⟩)))
  have h : f-r ≠ 0 := fun e => m z.t.D.old (Or.inl e)
  have u (i) := (z.t.D.v i).inverse (m i)
  obtain ⟨C⟩ := z.t.charts r a h
  let A : Seat59.Fixed f := ⟨z.y.G,z.t.D,r,h,u,C⟩
  obtain ⟨j,p,l⟩ := excess A big 0
  exact ⟨r,a,h,u,C,j,p,l,modelsOfCharts (charts h u C)⟩

def Geometric (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    (∀ h : Y.big, Area58.LogFrame (Y.surface h) → ChartsAt Y) ∧
    (¬Y.big → Cofinal z)

theorem fromGeometry (tails : Tails) (s : Geometric tails) : Remaining tails := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm
  obtain ⟨b,c⟩ := s cap f hf ns ng np nb nm cl gi cmp sm
  exact ⟨fun h F => modelsOfCharts (b h F),fun h _ => oneOfCofinal z (c h)⟩

end R27Plane65
end
