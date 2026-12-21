import Frozen
import R27Faces59

noncomputable section
namespace Count62
open Row27 Seat54 Seat56 Seat57 Seat58 Seat59 Filter
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical Topology
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
local instance : NumberField ground := ⟨⟩
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000

/-! Finiteness over the full algebraic real field, without pretending that
the field itself has only finitely many complex embeddings. -/
section Descent
open scoped Pointwise
def conjugates (P : Pol) : Set CP :=
  Set.range fun σ : K →ₐ[ℚ] ℂ => MvPolynomial.map σ.toRingHom P

theorem finiteConjugates (P : Pol) : (conjugates P).Finite := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    let roots := (minpoly ℚ a).aroots ℂ
    have ha : IsIntegral ℚ a :=
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).isIntegral
    apply ((roots.finite_toSet).image (MvPolynomial.C (σ := Fin 2))).subset
    rintro _ ⟨σ,rfl⟩
    refine ⟨σ a,Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero ha,?_⟩,?_⟩
    · rw [Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
    · exact (MvPolynomial.map_C _ _).symm
  | add P Q hp hq =>
    apply (hp.add hq).subset
    rintro _ ⟨σ,rfl⟩
    exact ⟨_,⟨σ,rfl⟩,_,⟨σ,rfl⟩,(map_add _ _ _).symm⟩
  | mul_X P i hp =>
    apply (hp.image (fun Q => Q * MvPolynomial.X i)).subset
    rintro _ ⟨σ,rfl⟩
    exact ⟨_,⟨σ,rfl⟩,by simp only [map_mul,MvPolynomial.map_X]⟩

theorem orbitExists (L : Family) : ∃ T, Orbit L T := by
  have hf : {P | member L P}.Finite :=
    (L.map Prod.fst).finite_toSet.union (L.map Prod.snd).finite_toSet
  have ha := hf.biUnion (fun P _ => finiteConjugates P)
  refine ⟨ha.toFinset,fun Q => ?_⟩
  rw [ha.mem_toFinset,Set.mem_iUnion₂]
  exact ⟨fun ⟨i,h,e⟩ => ⟨i,h,e⟩,fun ⟨i,h,e⟩ => ⟨i,h,e⟩⟩

theorem Block.drop (b : Block) : b.next + b.loss = b.old :=
  (Blowup60.closedDrop (Blowup60.series b.E) b.monic b.deg
    b.first b.second b.finite).2

theorem multiDrop (bs : List Block) :
    (bs.map Block.next).sum + (bs.map Block.loss).sum = (bs.map Block.old).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [add_add_add_comm,b.drop,ih]

theorem positiveLoss (bs : List Block) (hb : ∃ b ∈ bs, 0 < b.k) :
    0 < (bs.map Block.loss).sum := by
  obtain ⟨b,hm,hk⟩ := hb
  have hp : 0 < b.loss := Nat.mul_pos Module.finrank_pos (pow_pos hk 2)
  exact hp.trans_le (List.single_le_sum (fun n _ => Nat.zero_le n) b.loss (List.mem_map_of_mem hm))

/-- The returned charge is a sum of costs of whole steps, including the
initial and terminal masses. No step-count bound is required from geometry. -/
theorem terminate {L : Family} {T : Finset CP} (D : Tower L T) (s : D.State) :
    ∃ t : D.State, D.free t ∧ ∃ costs : List ℕ,
      costs.length ≤ costs.sum ∧ D.mass t + costs.sum = D.mass s := by
  by_cases h : D.free s
  · exact ⟨s,h,[],by simp⟩
  obtain ⟨u,r,bs,hb,hs,hu⟩ := D.step s h
  have eq : D.mass u + (bs.map Block.loss).sum = D.mass s := by
    rw [hu,hs,add_assoc,multiDrop]
  have pos := positiveLoss bs hb
  have lt : D.mass u < D.mass s := by omega
  obtain ⟨t,ht,c,hc,he⟩ := terminate D u
  refine ⟨t,ht,(bs.map Block.loss).sum :: c,?_⟩
  simp only [List.length_cons,List.sum_cons]
  omega
termination_by D.mass s

theorem resolve (build : Construction) (L : Family) :
    ∃ S : Surface, Nonempty (LogCharts S L) := by
  obtain ⟨T,hT⟩ := orbitExists L
  obtain ⟨D⟩ := build L T hT
  obtain ⟨t,ht,_⟩ := terminate D D.start
  exact D.finish t ht
end Descent

section Geometry
variable {G : IntegralPlane} {L : G.X.Modules}

theorem boundaryOnly (G : IntegralPlane) :
    ((bd G).support : Set G.base.X) = (Set.range G.base.ι)ᶜ := by
  rw [bd,Seat59.support]
  simp
  exact Set.image_univ

def integralChart (G : IntegralPlane) :
    Chart G.base.M G.base.ι (bd G).support 1 0 (OpenPlane G.base.B) :=
  ⟨G.base.u,G.base.op,genericPlane G.base.pos,
    IsLocalization.Away.lift_eq _ (rationalUnit G.base.pos),
    G.base.square,G.base.inside,fun q => (traceIff G.base 1 0 q).mp⟩

theorem noHit (S : Surface) (z : Plane) (w : Primes ground) :
    ¬ OAI.NumberTheory.Vojta.Hit S.base.base.M (bd S.base).support (pt S.base z) w := by
  intro h
  have h1 : S.base.base.B = 1 := S.allPrimes
  have e := chartHit (B := S.base.base.B) (integralChart S.base) S.base.base.baseEq
    (P := 1) (d := 1) (by simp) z 1 (by simp [liftRat,Row27.value]) w h
  have ne : (1 : 𝓞 ground) ∉ w.asIdeal :=
    fun mem => w.isPrime.ne_top (Ideal.eq_top_iff_one _ |>.mpr mem)
  simp [h1,ne] at e

theorem zeroCount (S : Surface) (z : Plane) :
    count S.base.base.M (bd S.base).support (pt S.base z) = 0 := by
  simp [count,noHit S z]

theorem hyperplaneBig (S : Surface) : Big S.base.π (pb S.projection S.O1) := by
  refine ⟨2,by simpa using S.dim,4,frequently_atTop.mpr ?_⟩
  intro n
  refine ⟨2*n,by omega,?_⟩
  let M := tensorPow (pb S.projection S.O1) (2*n)
  let _ := globals S.base.π M
  obtain ⟨fin,s,r,readback⟩ := S.sections n
  have inj : Function.Injective s := by
    intro p q e
    exact Subtype.ext ((readback p).symm.trans ((congrArg r e).trans (readback q)))
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [boxRank] at h
  change (2*n)^2 ≤ 4 * Module.finrank ℚ Γ(M,⊤)
  rw [mul_pow]
  exact Nat.mul_le_mul_left 4 ((Nat.pow_le_pow_left (Nat.le_succ n) _).trans h)

/-- Force a constant reference at every completion, using the one integral frame. -/
def planeFrames (F : Framed G L) (z : Plane) : Frames F.model F.b (pt G z) := by
  have ref (w : Primes ground) : Frame F.model F.b (pt G z) w (F.a z) :=
    F.whole.inLattice G.base.baseEq F.b z w
  refine ⟨fun _ => F.a z,Set.finite_singleton _ |>.subset (by
    rintro _ ⟨_,rfl⟩; exact Set.mem_singleton _),
    fun w => F.atlas.nonzero (ref w),ref,?_⟩
  intro w y hy V hv s hs
  obtain ⟨_,_,comp⟩ := F.atlas.compare (pt G z) w y hy
  obtain ⟨hx,_⟩ := comp V hv s
  exact ⟨hx,F.atlas.transition (ref w) ⟨y,hy,V,hv,s,hs,hx,rfl⟩⟩

theorem frameNonzero (F : Framed G L) (z : Plane) : F.a z ≠ 0 :=
  (Seat58.unitAt F.b _ _ _ (F.whole.baseChange _ _)).ne_zero

theorem heightEq (F : Framed G L) (z : Plane) :
    F.ht (geometric (pt G z)) = -Real.log (F.W z) := by
  have hn := frameNonzero F z
  have pn (v : InfinitePlace ground) : ‖v.embedding (F.a z)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hn)
  unfold Framed.ht
  erw [exactFormula F.model F.b F.met _ (minimal (pt G z)),Framed.W,Real.log_exp]
  change formula F.model F.b F.met (pt G z) 1 = _
  erw [formula,degreeOne,Nat.cast_one,div_one,finsum_congr (logOrder (planeFrames F z))]
  change (∑ᶠ w : Primes ground,Real.log (Seat57.place w (F.a z))) - _ = _
  rw [productLogs hn]
  simp only [Framed.norm,map_one,norm_one,mul_one,Real.log_mul (F.met.pos _).ne' (pn _),
    mul_add,Finset.sum_add_distrib]
  ring

theorem Hge (z : Plane) : 2 ≤ H z := le_max_left _ _
theorem Hpos (z : Plane) : 0 < H z := lt_of_lt_of_le (by norm_num) (Hge z)
theorem hypHeight (S : Surface) (z : Plane) :
    S.hyp.ht (geometric (pt S.base z)) = Real.log (supH z) := by
  have hw : ∑ v : InfinitePlace ground, (v.mult:ℝ) = 1 := by
    rw [← Nat.cast_sum,InfinitePlace.sum_mult_eq,degreeOne,Nat.cast_one]
  rw [heightEq,Framed.W,Real.log_exp]
  simp only [S.supMetric,Real.log_inv,← Finset.sum_mul,hw,one_mul,neg_neg]

/-- Literal real-threshold family. The cut is fixed before choosing the
height functions and the member of the family. -/
theorem threshold (cap : Capture) (S : Surface) {η : ℝ} (he : 0 < η) :
    ∃ B : BinaryPolynomial, B ≠ 0 ∧ ∀ᶠ R : ℝ in atTop, ∀ z : Plane,
      R ≤ H z → integerEvaluation B z ≠ 0 →
      S.omega.ht (geometric (pt S.base z)) < η * Real.log (H z) := by
  let G := S.base
  let _ := G.smooth
  let _ := G.proper
  let _ := G.integral
  have hp : 0 < η/2 := by positivity
  obtain ⟨Z,hc,hpr,_,hz⟩ := cap (K := ℚ) G.X G.π (bd G) (Seat59.normal S.snc)
    (pb S.projection S.O1) S.line (hyperplaneBig S) G.base.M (η/2) hp
  obtain ⟨B,hB,pull⟩ := planeEquation G.base.ι G.base.baseEq G.base.dense hc hpr
  let u := fun (R : ℝ) (p : AlgPt G.π) => ∃ z : Plane,
    R ≤ H z ∧ p = geometric (pt G z) ∧ η * Real.log (H z) ≤ S.omega.ht p
  have tr : ∀ᶠ R : ℝ in atTop, ∀ p, u R p →
      ∃ F : FieldOfDefinition p, Module.finrank ℚ F.F ≤ 1 ∧
        η/2 * Real.log R - 0 ≤ S.omega.ht p -
        (normalizedLogDiscriminant F.F + count G.base.M (bd G).support F.desc +
          η/2 * S.hyp.ht p) := by
    filter_upwards [eventually_ge_atTop 2] with R hR
    rintro _ ⟨z,hle,rfl,low⟩
    refine ⟨minimal (pt G z),degreeOne.le,?_⟩
    rw [show normalizedLogDiscriminant (minimal (pt G z)).F = 0 from noDisc]
    change _ ≤ _ - (0 + count G.base.M (bd G).support (pt G z) + _)
    erw [zeroCount S z,hypHeight S z]
    have hs : supH z ≤ H z := max_le_max (by norm_num) le_rfl
    have hpos : 0 < supH z := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    linarith only [low,mul_le_mul_of_nonneg_left (Real.log_le_log hpos hs) hp.le,
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith : 0 < R) hle) hp.le]
  refine ⟨B,hB,?_⟩
  filter_upwards [hz S.omega.ht S.hyp.ht (exactWeil _ _ _) (exactWeil _ _ _)
    u _ _ hp tr] with R hr
  intro z hle off
  exact lt_of_not_ge fun h => off (pull z (hr _ ⟨z,hle,rfl,h⟩))

theorem finiteBox (R : ℝ) : {z : Plane | H z < R}.Finite := by
  obtain ⟨m,hm⟩ := exists_nat_gt R
  apply ((Set.finite_Icc (-(m:ℤ)) (m:ℤ)).prod (Set.finite_Icc (-(m:ℤ)) (m:ℤ))).subset
  intro z hz
  have h : max |(z.1:ℝ)| |(z.2:ℝ)| ≤ m :=
    (le_max_right _ _).trans ((show H z < R from hz).trans hm).le
  have p (a : ℤ) (ha : |(a:ℝ)| ≤ m) : a ∈ Set.Icc (-(m:ℤ)) (m:ℤ) := by
    change -(m:ℤ) ≤ a ∧ a ≤ (m:ℤ)
    exact_mod_cast abs_le.mp ha
  exact ⟨p _ ((le_max_left _ _).trans h),p _ ((le_max_right _ _).trans h)⟩

/-- A single multiplier pays for every point below the real threshold. -/
theorem inverseWeight (cap : Capture) (S : Surface) {η : ℝ} (he : 0 < η) :
    ∃ (B : BinaryPolynomial) (A : ℝ), B ≠ 0 ∧ 1 ≤ A ∧
    ∀ z, integerEvaluation B z ≠ 0 → (S.omega.W z)⁻¹ ≤ A * H z ^ η := by
  obtain ⟨B,hB,evn⟩ := threshold cap S he
  obtain ⟨R,hR⟩ := eventually_atTop.mp evn
  obtain ⟨a,ha⟩ := ((finiteBox R).image (fun z => (S.omega.W z)⁻¹)).bddAbove
  refine ⟨B,max 1 a,hB,le_max_left _ _,fun z off => ?_⟩
  have one : 1 ≤ H z ^ η := Real.one_le_rpow (by linarith [Hge z]) he.le
  by_cases h : H z < R
  · exact (ha ⟨z,h,rfl⟩).trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _)) one))
  have lt := hR (H z) (le_of_not_gt h) z le_rfl off
  rw [heightEq] at lt
  apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans one) (le_max_left _ _))
  have hw : 0 < S.omega.W z := Real.exp_pos _
  have hp := Hpos z
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_inv,Real.log_rpow hp]
  exact lt.le
end Geometry

section Differential
open MvPolynomial
def slope (P : Pol) (z : Plane) (d : Dir) := ev z (dx P)*d.1 + ev z (dy P)*d.2

theorem alongZero (P : Pol) (z : Plane) (d : Dir) : along P z d 0 = ev z P := by
  simp [along,ev]

theorem alongDeriv (P : Pol) (z : Plane) (d : Dir) :
    HasDerivAt (along P z d) (slope P z d) 0 := by
  have hx (i : Fin 2) : HasDerivAt (along (X i) z d) (slope (X i) z d) 0 := by
    unfold along
    fin_cases i
    · simpa [slope,dx,dy,pderiv_X,Pi.single_apply] using
        (((hasDerivAt_id' (0:ℝ)).mul_const d.1).const_add (z.1:ℝ))
    · simpa [slope,dx,dy,pderiv_X,Pi.single_apply] using
        (((hasDerivAt_id' (0:ℝ)).mul_const d.2).const_add (z.2:ℝ))
  induction P using MvPolynomial.induction_on with
  | C a =>
    unfold along
    simpa [slope,dx,dy] using hasDerivAt_const (0:ℝ) (algebraMap K ℝ a)
  | add P Q hp hq =>
    have h : along (P+Q) z d = along P z d + along Q z d := by
      ext t; exact map_add _ _ _
    rw [h,show slope (P+Q) z d = slope P z d + slope Q z d by
      simp only [slope,map_add]; ring]
    exact hp.add hq
  | mul_X P i hp =>
    have h : along (P*X i) z d = along P z d * along (X i) z d := by
      ext t; exact map_mul _ _ _
    have e := hp.mul (hx i)
    rw [alongZero,alongZero] at e
    rw [h,show slope (P*X i) z d =
        slope P z d * ev z (X i) + ev z P * slope (X i) z d by
      simp only [slope,dx,dy,pderiv_mul,map_mul,map_add]; ring]
    exact e

theorem logPower {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f (f 0*a) 0) (m : ℕ) :
    HasDerivAt (fun t => f t ^ m) (f 0 ^ m * (m*a)) 0 := by
  induction m with
  | zero => simpa using hasDerivAt_const (0:ℝ) (1:ℝ)
  | succ m ih =>
    have e := ih.mul hf
    simp only [Pi.mul_def] at e
    simp only [pow_succ,Nat.cast_succ]
    convert e using 1
    ring

theorem logProduct {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f (f 0*a) 0)
    (hg : HasDerivAt g (g 0*b) 0) :
    HasDerivAt (fun t => f t * g t) (f 0*g 0*(a+b)) 0 := by
  convert hf.mul hg using 1
  ring

theorem logPole {f g : ℝ → ℝ} {u a : ℝ} (hf : HasDerivAt f u 0)
    (hg : HasDerivAt g (g 0*a) 0) (eq : ∀ᶠ t in 𝓝 (0:ℝ), f t * g t = 1) :
    u = -(f 0*a) := by
  have one : f 0 * g 0 = 1 := eq.self_of_nhds
  have hn : g 0 ≠ 0 := fun h => by simp [h] at one
  have h : HasDerivAt (f*g) 0 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq eq
  have e := (hf.mul hg).unique h
  apply mul_right_cancel₀ hn
  linear_combination e

theorem germSlope {P : Pol} {z : Plane} {d : Dir} {c a b : ℝ} {m n : ℕ}
    (h : Germ P z d c a b m n) :
    slope P z d = c ∨ slope P z d = -(ev z P*(c + m*a + n*b)) := by
  rcases h with h|⟨U,S,T,hu,hs,ht,eq⟩
  · exact Or.inl ((alongDeriv P z d).unique h)
  right
  have e := logPole (alongDeriv P z d)
    (logProduct (logProduct hu (logPower hs m)) (logPower ht n)) eq
  rwa [alongZero] at e

theorem bracketOne (r : ℝ) : 1 ≤ bracket r := le_max_left _ _
theorem bracketPos (r : ℝ) : 0 < bracket r := zero_lt_one.trans_le (bracketOne r)

theorem compactBound {I : Type} [TopologicalSpace I] [CompactSpace I] (f : I → ℝ)
    (h : Continuous f) : ∃ M : ℝ, 1 ≤ M ∧ ∀ i, |f i| ≤ M := by
  obtain ⟨C,hc⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨max 1 C,le_max_left _ _,fun i =>
    (Real.norm_eq_abs _).symm.le.trans ((hc i (Set.mem_univ _)).trans (le_max_right _ _))⟩

variable {S : Surface} {L : Family}

theorem logControl (A : LogCharts S L) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (P : Pol) (z : Plane) (v : Dir) (j : A.I),
      Germ P z v (A.c j) (A.a j) (A.b j) (A.m j) (A.n j) →
      |slope P z v| ≤ M * bracket (ev z P) := by
  obtain ⟨F,hf,af⟩ := compactBound A.c A.c.continuous
  obtain ⟨U,_,au⟩ := compactBound
    (fun i => A.c i + (A.m i:ℝ)*A.a i + (A.n i:ℝ)*A.b i) (by fun_prop)
  refine ⟨max F U,hf.trans (le_max_left _ _),fun P z v j hj => ?_⟩
  rcases germSlope hj with h|h
  · rw [h]
    exact (af j).trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (by exact zero_le_one.trans (hf.trans (le_max_left _ _)))
        (bracketOne _)))
  rw [h,abs_neg,abs_mul,mul_comm]
  exact mul_le_mul ((au j).trans (le_max_right _ _)) (le_max_right _ _) (abs_nonneg _)
    (zero_le_one.trans (hf.trans (le_max_left _ _)))

theorem wedgeIdentity (P Q : Pol) (z : Plane) (d e : Dir) :
    ev z (jac P Q) * (d.1*e.2 - d.2*e.1) =
      slope P z d * slope Q z e - slope P z e * slope Q z d := by
  simp only [jac,slope,map_sub,map_mul]
  ring

theorem wedge (A : LogCharts S L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : Plane, ∀ p ∈ L,
      |ev z (jac p.1 p.2)| * S.omega.W z ≤
        C * bracket (ev z p.1) * bracket (ev z p.2) := by
  obtain ⟨M,hm,h⟩ := logControl A
  obtain ⟨D,hd,scale⟩ := compactBound A.scale A.scale.continuous
  refine ⟨2*M^2*D,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hm)) hd,?_⟩
  intro z p hp
  obtain ⟨d,e,i,w,localData⟩ := A.lift z
  have hp1 : member L p.1 := Or.inl (List.mem_map_of_mem hp)
  have hp2 : member L p.2 := Or.inr (List.mem_map_of_mem hp)
  have pair (v u : Dir) (hv : v = d ∨ v = e) (hu : u = d ∨ u = e) :
      |slope p.1 z v * slope p.2 z u| ≤
        (M * bracket (ev z p.1)) * (M * bracket (ev z p.2)) := by
    obtain ⟨j,hj⟩ := localData _ hp1 v hv
    obtain ⟨k,hk⟩ := localData _ hp2 u hu
    rw [abs_mul]
    exact mul_le_mul (h _ _ _ _ hj) (h _ _ _ _ hk) (abs_nonneg _)
      ((abs_nonneg _).trans (h _ _ _ _ hj))
  rw [w,← mul_assoc,← abs_mul,wedgeIdentity]
  apply le_trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (scale i)) (abs_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (pair d e (.inl rfl) (.inr rfl)) (pair e d (.inr rfl) (.inl rfl))))
    (zero_le_one.trans hd))
  exact le_of_eq (by ring)
end Differential

/-- One model, one Capture instance, one affine equation. -/
theorem simultaneous : Target := by
  intro cap build L η he
  obtain ⟨S,⟨charts⟩⟩ := resolve build L
  obtain ⟨B,A,hB,ha,lo⟩ := inverseWeight cap S he
  obtain ⟨D,hd,hi⟩ := wedge charts
  refine ⟨B,D*A,hB,one_le_mul_of_one_le_of_one_le hd ha,?_⟩
  intro z off p hp
  have hw : 0 < S.omega.W z := Real.exp_pos _
  have hu := hi z p hp
  unfold Estimate
  calc
    _ = (|ev z (jac p.1 p.2)| * S.omega.W z) * (S.omega.W z)⁻¹ := by
      rw [mul_inv_cancel_right₀ hw.ne']
    _ ≤ D * bracket (ev z p.1) * bracket (ev z p.2) * (A * H z ^ η) :=
      mul_le_mul hu (lo z off) (by positivity) ((by positivity : 0 ≤
        |ev z (jac p.1 p.2)| * S.omega.W z).trans hu)
    _ = _ := by ring

section Jets
open MvPolynomial

theorem jacMul (P Q v : Pol) :
    jac (P*Q) v = jac P v * Q + P * jac Q v := by
  simp only [jac,dx,dy,pderiv_mul]
  ring

theorem jacSub (F u v : Pol) : jac (sub u v F) v = jac u v * sub u v (dx F) := by
  have hX (i : Fin 2) : jac (sub u v (X i)) v = jac u v * sub u v (dx (X i)) := by
    fin_cases i <;> simp [sub,dx,pderiv_X,jac]
    ring
  induction F using MvPolynomial.induction_on with
  | C a => simp [sub,jac,dx,dy]
  | add P Q hp hq =>
    rw [map_add,map_add,map_add,mul_add,← hp,← hq]
    simp only [jac,map_add]
    ring
  | mul_X P i hp =>
    rw [map_mul,jacMul,hp,hX]
    simp only [dx,pderiv_mul,map_add,map_mul]
    ring

theorem jetDet (F u v : Pol) (Δ : K) (h : jac u v = MvPolynomial.C Δ) (i : ℕ) :
    jac (jet F u v i) v = MvPolynomial.C Δ * jet F u v (i+1) := by
  rw [jet,jacSub,h,jet,Function.iterate_succ_apply']

theorem stepBound {F u v : Pol} {Δ : K} {i : ℕ} {η C : ℝ} {z : Plane}
    (ne : Δ ≠ 0) (det : jac u v = MvPolynomial.C Δ) (he : 0 < η)
    (bound : Estimate (jet F u v i) v η C z) :
    bracket (ev z (jet F u v (i+1))) ≤
      max 1 (C / |algebraMap K ℝ Δ|) * H z ^ η *
        bracket (ev z (jet F u v i)) * bracket (ev z v) := by
  have hn : 0 < |algebraMap K ℝ Δ| := abs_pos.mpr ((map_ne_zero _).mpr ne)
  have hh := Real.one_le_rpow (show 1 ≤ H z by linarith [Hge z]) he.le
  have h1 : 1 ≤ max 1 (C / |algebraMap K ℝ Δ|) := le_max_left _ _
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h1 hh) (bracketOne _)) (bracketOne _)
  unfold Estimate at bound
  have c : ev z (MvPolynomial.C Δ) = algebraMap K ℝ Δ := MvPolynomial.eval₂Hom_C _ _ _
  rw [jetDet F u v Δ det,map_mul,c,abs_mul,mul_comm |(algebraMap K ℝ) Δ|] at bound
  apply le_trans ((le_div_iff₀ hn).mpr bound)
  rw [← div_mul_eq_mul_div,← div_mul_eq_mul_div,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hh))
    (bracketPos _).le) (bracketPos _).le

theorem jets : JetsTarget := by
  intro cap build F u v Δ ne det k η he
  obtain ⟨B,C,hB,hC,h⟩ := simultaneous cap build (derivatives F u v k) η he
  refine ⟨B,C,hB,hC,fun z off => ⟨h z off,?_⟩⟩
  intro i hi
  induction i with
  | zero => simp [jet]
  | succ i ih =>
    have hp : (jet F u v i,v) ∈ derivatives F u v k :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    have hb : Estimate (jet F u v i) v η C z := h z off (jet F u v i,v) hp
    have st := stepBound (F := F) (u := u) (v := v) (Δ := Δ) (i := i)
      (η := η) (C := C) (z := z) ne det he hb
    have hh := Hpos z
    have hn : 0 ≤ max 1 (C / |algebraMap K ℝ Δ|) := zero_le_one.trans (le_max_left _ _)
    refine st.trans ?_
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)) (bracketPos _).le)
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul,Real.rpow_add hh]
    exact le_of_eq (by ring)

theorem paidJets (cap : Capture) (build : Construction) (f : BinaryPolynomial)
    (hf : ∀ z, 0 ≤ integerEvaluation f z) : PaidJets f := by
  intro F u v Δ ne det k η he
  obtain ⟨B,C,hB,hC,h⟩ := jets cap build F u v Δ ne det k η he
  exact ⟨B,C,hB,hC,h,Split55.fixedCurve f B hf hB⟩

theorem remaining (build : Construction) (tail : ArithmeticTail) : RemainingCounts := by
  intro cap f hf ns ng np
  exact tail f hf ns ng np (paidJets cap build f hf)

theorem application : Adapter := by
  intro tv geo build tail
  exact conditionalStatement tv geo Split55.resolvePlane (remaining build tail)
end Jets


/-- The length budget is for the finite set of all conjugates, with
coincident conjugates counted once. -/
theorem resolveBudget (build : Construction) (L : Family) :
    ∃ (T : Finset CP) (_ : Orbit L T) (D : Tower L T) (s : D.State) (costs : List ℕ),
      D.free s ∧ costs.length ≤ costs.sum ∧
      D.mass s + costs.sum = ∑ Q ∈ T, Q.totalDegree ^ 2 ∧
      ∃ S : Surface, Nonempty (LogCharts S L) := by
  obtain ⟨T,hT⟩ := orbitExists L
  obtain ⟨D⟩ := build L T hT
  obtain ⟨s,hs,c,hl,hc⟩ := terminate D D.start
  exact ⟨T,hT,D,s,c,hs,hl,hc.trans D.initial,D.finish s hs⟩

theorem modelChecks (S : Surface) :
    S.base.base.M.S₀ = ∅ ∧ (bd S.base).radical = bd S.base ∧
      IsLogCanonicalBundle S.base.π (bd S.base) (logL S.base) := by
  obtain ⟨K₀,F,hk,hf⟩ := S.canonical
  exact ⟨rfl,Seat59.reduced _ _ _,Seat59.selected hk hf⟩

theorem clearEquation (B : BinaryPolynomial) (hB : B ≠ 0) :
    ∃ (d : ℕ) (P : ZPlane), 0 < d ∧ P ≠ 0 ∧ toQ P = d*B ∧
      ∀ z, (atZ z P : ℚ) = d * integerEvaluation B z ∧
        (atZ z P = 0 ↔ integerEvaluation B z = 0) := by
  obtain ⟨d,hd,P,hp⟩ := clearPoly B
  have dne : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  refine ⟨d,P,Nat.pos_of_ne_zero hd,fun h => ?_,hp,fun z => ?_⟩
  · rw [h,map_zero] at hp
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hd) hB hp.symm
  have eq : (atZ z P : ℚ) = d * integerEvaluation B z := by
    rw [← evalCompat,hp,map_mul,map_natCast]
    rfl
  refine ⟨eq,?_⟩
  rw [← Int.cast_eq_zero (α := ℚ),eq,mul_eq_zero,or_iff_right dne]

section Signed
open Faces59
/-- The leading ordinary jet rate is an input here. No condition on the
sign of a, no varying cut at a fixed point, and no moving derivative. -/
theorem signedFace (cap : Capture) (build : Construction) (F u v : Pol) (Δ : K)
    (ne : Δ ≠ 0) (det : jac u v = MvPolynomial.C Δ) (k : ℕ)
    {U : Ulim} (T : Tail U) (off : ∀ P : BinaryPolynomial, P ≠ 0 →
      ∀ᶠ p in (U : Filter Faces59.Point), integerEvaluation P p.2 ≠ 0)
    (a b w lam B : ℝ) (hb : 0 < b) (hB : 0 < B)
    (size : ∀ᶠ p in (U : Filter Faces59.Point), H p.2 ≤ Faces59.scale p ^ B)
    (small : ∀ e : ℝ, 0 < e → ∀ᶠ p in (U : Filter Faces59.Point),
      bracket (ev p.2 (sub u v F)) ≤ Faces59.scale p ^ (lam + e))
    (vr : Rate U (fun p => ev p.2 v) b)
    (jr : Rate U (fun p => ev p.2 (jet F u v k)) (w-k*a)) :
    w ≤ lam + k*(a+b) := by
  by_contra! bad
  let e := (w - (lam+k*(a+b))) / (2*(B*k+1))
  have he : 0 < e := div_pos (sub_pos.mpr bad) (by positivity)
  have gap : 0 + B*(k*e) + (lam+e) + (k*b) < w-k*a := by
    have h : e * (2*(B*k+1)) = w - (lam+k*(a+b)) := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨P,C,hp,_,j⟩ := jets cap build F u v Δ ne det k e he
  let A := max 1 (C / |algebraMap K ℝ Δ|)
  have ha : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have rr := (((Rate.const T (pow_pos ha k).ne').mul (T.pow (B*(k*e)))).mul
    (T.pow (lam+e))).mul (vr.pow k)
  obtain ⟨p,⟨⟨⟨⟨lt,away⟩,large⟩,sz⟩,sm⟩,pos⟩ :=
    ((((((Rate.compare T rr jr gap).and (off P hp)).and
      ((vr.large T hb).eventually (eventually_ge_atTop 1))).and size).and
        (small e he)).and T.pos).exists
  have bound := ((j p.2 away).2 k le_rfl)
  have ht : 0 < H p.2 := Hpos _
  have pow := Real.rpow_le_rpow ht.le sz (by positivity : 0 ≤ (k:ℝ)*e)
  rw [← Real.rpow_mul pos.le] at pow
  have hv : bracket (ev p.2 v) = |ev p.2 v| := max_eq_right large
  rw [hv] at bound
  have ll := (show |ev p.2 (jet F u v k)| ≤ _ from le_max_right (1:ℝ) _).trans bound
  have up := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left pow (pow_pos ha k).le) sm
      (bracketPos _).le (by positivity)) (pow_nonneg (abs_nonneg (ev p.2 v)) k)
  simp only [abs_mul,abs_pow,abs_of_pos ha,abs_of_pos (Real.rpow_pos_of_pos pos _)] at lt
  exact lt.not_ge (ll.trans up)
end Signed

section Tests
open MvPolynomial

theorem coordinateDet : jac x y = 1 := by
  simp [jac,x,y,dx,dy,pderiv_X]

theorem legal : Legal := by
  refine ⟨one_ne_zero,coordinateDet,fun η he z => ⟨by simp [integerEvaluation,PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation],?_⟩⟩
  rw [Estimate,coordinateDet,map_one,abs_one,one_mul]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith [Hge z]) he.le)
      (bracketOne _)) (bracketOne _)

theorem cuspDet : jac (x^2-y^3) y = 2*x := by
  simp [jac,x,y,dx,dy,pderiv_X]

theorem excluded : Exclusion := by
  intro C
  obtain ⟨n,hn⟩ := exists_int_gt (max 2 C)
  obtain ⟨hn2,hc⟩ := max_lt_iff.mp hn
  have hp : 0 < (n:ℝ) := by linarith
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have h2 : (2:ℤ) ≤ n := by exact_mod_cast hn2.le
  let z : Plane := ((n^2)^3,(n^2)^2)
  have ax : (z.1:ℝ) = (n:ℝ)^6 := by dsimp [z]; push_cast; ring
  have ay : (z.2:ℝ) = (n:ℝ)^4 := by dsimp [z]; push_cast; ring
  have ex : ev z x = (n:ℝ)^6 := by simpa [ev,x] using ax
  have ey : ev z y = (n:ℝ)^4 := by simpa [ev,y] using ay
  have ep : ev z (x^2-y^3) = 0 := by rw [map_sub,map_pow,map_pow,ex,ey]; ring
  have eh : H z = (n:ℝ)^6 := by
    rw [H,ax,ay,abs_of_pos (by positivity),abs_of_pos (by positivity),
      max_eq_left (pow_le_pow_right₀ h1 (by decide : 4 ≤ 6)),
      max_eq_right (hn2.le.trans (le_self_pow₀ h1 (by decide : 6 ≠ 0)))]
  have er : H z ^ ((1:ℝ)/6) = (n:ℝ) := by
    rw [eh,← Real.rpow_natCast_mul hp.le]
    norm_num
  refine ⟨n^2,h2.trans (le_self_pow₀ (by omega : 1 ≤ n) (by decide : 2 ≠ 0)),?_⟩
  change ¬ Estimate _ _ _ _ z
  rw [Estimate,cuspDet,map_mul,map_ofNat,ex,er,ep,ey,bracket,bracket,
    abs_zero,max_eq_left zero_le_one,mul_one,abs_of_pos (by positivity),
    abs_of_pos (by positivity),max_eq_right (one_le_pow₀ h1)]
  apply not_le_of_gt
  calc
    _ = C * (n:ℝ)^5 := by ring
    _ < (2*n) * (n:ℝ)^5 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = _ := by ring
end Tests

end Count62
end
