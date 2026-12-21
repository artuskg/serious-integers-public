import R27Lists67
noncomputable section
namespace R27Lists67.Scalar
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter
open R27Canonical64 R27Terminal63 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Seat54
open scoped Topology Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
local instance : NumberField ground := ⟨⟩

/-- A scalar-extended regular function, expressed by a finite sum of pure
tensors. No assertion of injectivity of this presentation is needed. -/
def read {R : Type} [CommRing R] (l : List (ℂ × R)) (y : R →+* ℂ) :=
  (l.map (fun p => p.1 * y p.2)).sum

variable {f : BinaryPolynomial} {s : Surface f}
def PatchAt (F : LogFrame s) (T : Tests) (P : Piece s) (v : InfinitePlace ground)
    (q : P.R →+* ℂ) : Prop :=
  ∃ (I : Axes) (w : XY) (C : Parameters I w) (g : XY → XY)
    (u : (P.R →+* ℂ) → XY) (K : Set (P.R →+* ℂ)) (a b : List (ℂ × P.R)),
    C.Route g ∧ (∀ i, C.Pencil (T i ∘ g)) ∧
    IsCompact K ∧ K ∈ 𝓝 q ∧ ContinuousOn u K ∧ u q = w ∧
    (∀ y ∈ K, RealPoint y → u y = w → y = q) ∧ read b q ≠ 0 ∧
    ∀ᶠ y in 𝓝 q, RealPoint y → ∀ z, Over P v y z →
      I.ok (u y) ∧ g (u y) = start.p z ∧
      ((level f z - s.r : ℝ) : ℂ) * v.embedding (F.a z) * read b y =
        (volume I (fun t => (fderiv ℝ g t).det) (u y) : ℂ) * read a y * frameValue F P y

def Patches {Y : Seat59.Fixed f} (F : LogFrame s) (a : s.X ⟶ Y.G.X) (T : Tests) : Prop :=
  ∀ (A : Boxes s) (v : InfinitePlace ground) (i : A.I) (q : (A.P i).R →+* ℂ),
    q ∈ (A.P i).K → supp ((spMap q ≫ (A.P i).i) ≫ a) ∉ R27Tail65.Affine.U Y.G.base.ι →
    (∀ z₀, ∃ᶠ y in 𝓝 q, ∃ z, Over (A.P i) v y z ∧ z ≠ z₀) →
    RealPoint q → PatchAt F T (A.P i) v q

/-- Old surface first. On a refinement choose the integral model before
all places and boxes. The level is unchanged. -/
def ModelAt (Y : Seat59.Fixed f) (h : Y.big) (F : LogFrame (Y.surface h)) (T : Tests) : Prop :=
  Patches (Y := Y) F (𝟙 Y.G.X) T ∨
  ∃ (X : Area58.Base f) (a : X.X ⟶ Y.G.X), X.r = Y.r ∧ X.ι ≫ a = Y.G.base.ι ∧
    a ≫ Y.G.π = X.π ∧ Extends Y X ∧
    ∃ (m : Model X.π (logCanonicalBundle X.π X.Δ))
      (b : StalkCoordinates (logCanonicalBundle X.π X.Δ))
      (W : Seat59.Whole m X.ι) (D : Seat58.Atlas m b) (H : Hermitian X.π b),
      ∀ B : Big X.π (logCanonicalBundle X.π X.Δ),
        Patches (Y := Y) (Seat59.comparison ⟨X,B⟩ W D H) a T

/-- A single frame at the selected level suffices. The finite invariant
polynomial families are supplied to the constructor, not owed by it. -/
def Build (Y : Seat59.Fixed f) : Prop :=
  ∀ (h : Y.big), let F := Y.strip h
    ∀ G : Lattice, Area58.reach G → ∀ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 →
    elementary (fun x => (plain A x,plain B x)) k →
    (∀ z, (plain A (start.p z),plain B (start.p z)) = G.p z) →
    (OrbitList (axesList f A B) → ModelAt Y h F (axesList f A B)) ∧
      ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' →
      Coefficients D → OrbitList (productList f A B D) → ModelAt Y h F (productList f A B D)

def Selected (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    let Y := if Squarefree (f - (z.fixed.r:BinaryPolynomial)) ∧ z.fixed.big then z.fixed
      else Meeting.A z t (meet z t hd)
    Squarefree (f - (Y.r:BinaryPolynomial)) → Build Y

theorem readOne {R : Type} [CommRing R] (q : R →+* ℂ) (c : ℂ) (a : R) :
    read [(c,a)] q = c * q a := by simp [read]

theorem readContinuous {R : Type} [CommRing R] (l : List (ℂ × R)) :
    Continuous (read l) := by
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    have e : read (p::l) = fun y => p.1*y p.2 + read l y := by
      funext y
      simp [read]
    rw [e]
    exact (continuous_const.mul (evalContinuous p.2)).add ih

theorem enlarge {F : LogFrame s} {T : Tests} {P : Piece s} {v : InfinitePlace ground}
    {q : P.R →+* ℂ} (a : LocalChart F T P v q) : PatchAt F T P v q := by
  obtain ⟨I,w,C,g,u,K,r,b,path,tests,ck,nb,cu,uq,one,nz,h⟩ := a
  refine ⟨I,w,C,g,u,K,[(1,r)],[(1,b)],path,tests,ck,nb,cu,uq,one,?_,?_⟩
  · simpa only [readOne,one_mul] using nz
  simpa only [readOne,one_mul] using h

theorem patchWord (F : LogFrame s) (T : Tests) (P : Piece s)
    (v : InfinitePlace ground) (q : P.R →+* ℂ) (l : PatchAt F T P v q) :
    BoundaryWord F start.p T P v q := by
  obtain ⟨I,w,C,g,u,K,a,b,path,tests,ck,nb,cu,uq,one,nz,h⟩ := l
  obtain ⟨J,word⟩ := C.wordOfRoute path
  obtain ⟨_,_,d,det,der⟩ := sound word
  obtain ⟨ξ,eq,cξ,inv⟩ := inverseOnSamples (v := v) ck nb cu one g (by
    filter_upwards [h] with y hy z hz
    exact (hy (liftReal hz) z hz).2.1)
  have ca := (readContinuous a).continuousAt.comp cξ
  have cb := (readContinuous b).continuousAt.comp cξ
  have n : (read b ∘ ξ) w ≠ 0 := by rwa [Function.comp_apply,eq]
  have cont := cu.continuousAt nb
  have tend : Tendsto u (𝓝 q) (𝓝 w) := uq ▸ cont
  refine ⟨I,w,g,J,u,ξ,fun t => read a (ξ t) / read b (ξ t),word,
    fun i => C.clearPencil (tests i),cont,uq,cξ,ca.div cb n,?_⟩
  filter_upwards [h,inv,(readContinuous b).continuousAt.eventually_ne nz,
    tend.eventually der] with y hy iy ny dy z hz
  obtain ⟨ok,readback,vol⟩ := hy (liftReal hz) z hz
  refine ⟨ok,readback,iy z hz,?_⟩
  unfold Coeff
  rw [iy z hz]
  unfold volume at vol ⊢
  dsimp only at vol
  rw [(dy ok).2.fderiv,det] at vol
  apply mul_right_cancel₀ ny
  rw [vol]
  field_simp

theorem boundary {Y : Seat59.Fixed f} {F : LogFrame s} {a : s.X ⟶ Y.G.X}
    {T : Tests} (h : Patches (Y := Y) F a T) : Boundary (Y := Y) F a start.p T := by
  intro A v i q hq out lim
  exact patchWord F T _ v q (h A v i q hq out lim (limitReal lim))

theorem enlargeAll {Y : Seat59.Fixed f} {F : LogFrame s} {a : s.X ⟶ Y.G.X}
    {T : Tests} (h : RealCharts (Y := Y) F a T) : Patches (Y := Y) F a T :=
  fun A v i q hq out lim real => enlarge (h A v i q hq out lim real)

theorem enlargeModel {Y : Seat59.Fixed f} {h : Y.big} {F : LogFrame (Y.surface h)}
    {T : Tests} (d : GeometryAt Y h F T) : ModelAt Y h F T := by
  rcases d with old|⟨X,a,l,p,q,r,m,b,W,D,H,w⟩
  · exact .inl (enlargeAll old)
  exact .inr ⟨X,a,l,p,q,r,m,b,W,D,H,fun B => enlargeAll (w B)⟩

theorem ofFamily {Y : Seat59.Fixed f} (d : Family Y) : Build Y := by
  intro h F G hg A B k hk el same
  obtain ⟨a,b⟩ := d h F G hg A B k hk el same
  exact ⟨fun _ => enlargeModel a,fun D ht hr hc hd K _ => enlargeModel (b D ht hr hc hd K)⟩

theorem resolveModel {Y : Seat59.Fixed f} {h : Y.big} {F : LogFrame (Y.surface h)}
    {T : Tests} (d : ModelAt Y h F T) : Resolution Y T := by
  rcases d with old|⟨X,a,l,p,q,r,m,b,W,D,H,w⟩
  · exact onSelected h F T (boundary old)
  have B := keepBig r h
  exact ⟨⟨X,B⟩,Seat59.comparison ⟨X,B⟩ W D H,a,fun _ => l,p,q,boundary (w B)⟩

theorem level (Y : Seat59.Fixed f) (sf : Squarefree (f - (Y.r:BinaryPolynomial)))
    (work : Build Y) (h : Y.big) (G : Lattice) (hg : Area58.reach G) (A B : BinaryPolynomial)
    (k : ℝ) (hk : |k| = 1) (el : elementary (fun x => (plain A x,plain B x)) k)
    (same : ∀ z, (plain A (start.p z),plain B (start.p z)) = G.p z) :
    ExactList Y (axesList f A B) ∧ ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r →
      IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' → ExactList Y (productList f A B D) := by
  obtain ⟨a,b⟩ := work h G hg A B k hk el same
  have orbit := axesOrbit f A B
  refine ⟨exactList sf orbit (resolveModel (a orbit)),?_⟩
  intro D ht hr hc hd
  have field := normalField D hr hc hd
  have pr := productOrbit f A B D ht field
  exact exactList sf pr (resolveModel (b D ht hr hc hd field pr))

theorem need (Y : Seat59.Fixed f) (sf : Squarefree (f - (Y.r:BinaryPolynomial)))
    (work : Build Y) : Needs Y := by
  intro h _ G hg A B k hk el same
  obtain ⟨a,b⟩ := level Y sf work h G hg A B k hk el same
  exact ⟨a.resolution,fun D ht hr hc hd => (b D ht hr hc hd).resolution⟩

theorem fromGuarded (tails : Tails) (old : Guarded tails) : Selected tails := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf
  have w : Chosen z t (meet z t hd) := old cap f hf ns ng np nb nm cl gi cmp sm
  apply ofFamily
  unfold Y
  unfold Chosen at w
  split
  · rename_i h
    rwa [ite_eq_left h] at w
  rename_i h
  rwa [ite_eq_right h] at w

theorem selectOne {U : Blowup60.Tower f} (z : Reached U) (t : Trace z.y) (m : Meeting z t)
    (d : let Y := if Squarefree (f - (z.fixed.r:BinaryPolynomial)) ∧ z.fixed.big then z.fixed
      else Meeting.A z t m
      Squarefree (f - (Y.r:BinaryPolynomial)) → Build Y) : AtOne z t m := by
  dsimp only at d
  unfold AtOne
  split
  · rename_i yes
    rw [ite_eq_left yes] at d
    exact need z.fixed yes.1 (d yes.1)
  rename_i no
  rw [ite_eq_right no] at d
  exact need (Meeting.A z t m) m.reduced (d m.reduced)

theorem residualOf (tails : Tails) (work : Selected tails) (low : Escape tails) :
    Residual tails := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t
  exact ⟨selectOne z t (meet z t hd) (work cap f hf ns ng np nb nm cl gi cmp sm),
    low cap f hf ns ng np nb nm cl gi cmp sm⟩

theorem applyAt (tv : TVSpec) (tails : Tails) (sector : R27Sector66.Frontier tails)
    (low : Escape tails) (work : Selected tails) : PolynomialValues.Statement :=
  assemble tv tails sector (residualOf tails work low)

theorem final (tv : TVSpec) (sector : R27Sector66.Frontier tails67)
    (low : Escape tails67) (work : Selected tails67) : PolynomialValues.Statement :=
  applyAt tv tails67 sector low work
end R27Lists67.Scalar
end
