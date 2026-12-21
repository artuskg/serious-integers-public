import R27Sector65Boundary
import R27Sector65Support
import R27Canonical64

/-! Both affine fibres of the selected extension and a reduction retaining
the original signed-sector guards and the original plane work. -/
noncomputable section
namespace R27Sector65
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory hiding evaluation
open CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open R27Smooth62 R27Terminal63 R27Canonical64 Polynomial
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
variable {f : R} (Y : Seat59.Fixed f)

abbrev constants := (closedMap Y).comp (MvPolynomial.C : ℚ →+* R)
abbrev ev := evalRingHom (Y.r:ℚ)

theorem closedSquare :
    IsPullback (spMap (closedMap Y)) (spMap (constants Y))
      (spMap (atBase f)) (spMap (ev Y)) := by
  have comm : CommRingCat.ofHom (ev Y) ≫ CommRingCat.ofHom (constants Y) =
      CommRingCat.ofHom (atBase f) ≫ CommRingCat.ofHom (closedMap Y) := by
    apply CommRingCat.hom_ext
    change (constants Y).comp (ev Y) = (closedMap Y).comp (atBase f)
    apply Polynomial.ringHom_ext
    · intro a; simp [constants,ev]
    simp only [ev,RingHom.comp_apply,coe_evalRingHom,eval_X,baseX,constants,map_natCast]
    exact (Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))).symm
  let T := PushoutCocone (CommRingCat.ofHom (ev Y)) (CommRingCat.ofHom (atBase f))
  have kills (s : T) : levelIdeal Y ≤ RingHom.ker s.inr.hom := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [RingHom.mem_ker,map_sub,sub_eq_zero,map_natCast]
    have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) X
    change s.inl.hom (ev Y X) = s.inr.hom (atBase f X) at e
    simpa [ev] using e.symm
  let d := fun s : T => CommRingCat.ofHom (Ideal.Quotient.lift (levelIdeal Y) s.inr.hom (kills s))
  have sq : IsPushout (CommRingCat.ofHom (ev Y)) (CommRingCat.ofHom (atBase f))
      (CommRingCat.ofHom (constants Y)) (CommRingCat.ofHom (closedMap Y)) := by
    refine ⟨⟨comm⟩,⟨PushoutCocone.IsColimit.mk comm d
      (fun _ => CommRingCat.hom_ext (RingHom.ext_rat _ _)) ?_ ?_⟩⟩
    · intro s; apply CommRingCat.hom_ext; exact RingHom.ext fun _ => rfl
    intro s m _ hr
    apply CommRingCat.hom_ext
    refine RingHom.ext fun z => ?_
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) p
  exact sq.op.map Scheme.Spec

/-- The comparison takes place on both charts of this same extension.
The closed pullback is the affine part, with no surjectivity assertion on
restriction of sections of the projective surface. -/
theorem onPencil (P : Extension Y) (tr : Transcendental ℚ f) (cmp : Compared P tr) :
    IsPullback (spMap (j f)) (P.affine tr) Y.G.base.ι P.q ∧
    IsPullback (spMap (closedMap Y)) (spMap (constants Y))
      (Y.G.base.ι ≫ P.g) (spMap (ev Y) ≫ P.chart) := by
  refine ⟨cmp.2.2.2.2.2.2.1,?_⟩
  rw [P.agree]
  have sq := closedSquare Y
  have eq : spMap (closedMap Y) ≫ spMap (atBase f) ≫ P.chart =
      spMap (constants Y) ≫ spMap (ev Y) ≫ P.chart := by
    rw [← Category.assoc,sq.w,Category.assoc]
  have := P.op
  refine ⟨⟨eq⟩,⟨PullbackCone.IsLimit.mk eq
    (fun s => sq.lift s.fst s.snd ((cancel_mono P.chart).mp ?_)) ?_ ?_ ?_⟩⟩
  · rw [Category.assoc,Category.assoc]
    exact s.condition
  · intro s; exact sq.lift_fst _ _ _
  · intro s; exact sq.lift_snd _ _ _
  intro s m hm hn
  exact sq.hom_ext (hm.trans (sq.lift_fst _ _ _).symm) (hn.trans (sq.lift_snd _ _ _).symm)

/-- Primality and an actual rational point on the selected affine fibre.
The retraction is induced by evaluation at the very cone representative. -/
theorem selectedPoint {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f)) :
    (levelIdeal Y).IsPrime ∧ ∃ z ∈ cone s t, integerEvaluation f z = Y.r ∧
      ∃ ρ : R ⧸ levelIdeal Y →+* ℚ, ρ.comp (constants Y) = RingHom.id ℚ ∧
        ∀ Q : R, ρ (closedMap Y Q) = integerEvaluation Q z := by
  have prime : Prime (f - (Y.r:R)) := by simpa using primeLevel hs arc Y.r
  obtain ⟨z,hz,e⟩ := arc.2.2 (show (Y.r:ℝ) ∈ Set.range (Nat.cast : ℕ → ℝ) from ⟨_,rfl⟩)
  have he : integerEvaluation f z = Y.r := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_natCast,← lifted_value]
    exact e
  let ρ : R →+* ℚ := MvPolynomial.eval ![(z.1:ℚ),(z.2:ℚ)]
  have kills : levelIdeal Y ≤ RingHom.ker ρ := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [RingHom.mem_ker,map_sub,map_natCast,sub_eq_zero]
    exact he
  exact ⟨(Ideal.span_singleton_prime Y.genuine).mpr prime,z,hz,he,
    Ideal.Quotient.lift _ ρ kills,RingHom.ext_rat _ _,fun _ => rfl⟩

theorem nonemptyMarks (P : Extension Y) (tr : Transcendental ℚ f) (cmp : Compared P tr) :
    ∃ x ∈ P.marks.support, P.q x ∈ P.horizontal ∧
      letI := (P.residueMap x).toAlgebra
      let F := (P.curve.residueField x : Type)
      0 < Nat.card (F →ₐ[E f] AlgebraicClosure (E f)) ∧
      Nat.card (F →ₐ[E f] AlgebraicClosure (E f)) = Module.finrank (E f) F := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,support,_,⟨x,hx⟩⟩ := cmp
  have hor : P.q x ∈ P.horizontal := (show x ∈ P.q ⁻¹' P.horizontal from support ▸ hx)
  refine ⟨x,hx,hor,?_⟩
  let _ := (P.residueMap x).toAlgebra
  obtain ⟨fin,_,e⟩ := P.residueSplits tr x hx
  exact ⟨e.symm ▸ Module.finrank_pos,e⟩

theorem degreeBranch {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (hd : 2 < f.totalDegree) (h : Margins Y) :
    RestrictionData Y.adj ∧ Simultaneous Y := by
  have pos : 0 < f.totalDegree := by omega
  obtain ⟨sup,pair⟩ := numerical Y hd h
  exact synchronize Y hs arc pos ((poleCriterion Y pos).mpr sup) pair


/-- In the composed case, even one power has a linear dimension bound.
The expansion is in powers of the *actual chosen* fibre equation. -/
theorem composedRank (hd : 0 < f.totalDegree) (comp : Composed Y) (m : ℕ) :
    Module.finrank ℚ (Y.adj.W m) ≤ 2*(Y.adj.D*m)/f.totalDegree+1 := by
  classical
  let k := Y.adj.D*m
  let d := f.totalDegree
  let g := f-(Y.r:R)
  have deg (P : R) (p : P ∈ Y.adj.W m) : P.totalDegree ≤ 2*k := by
    apply Finset.sup_le
    intro u h
    rw [Origin62.weight,two_mul]
    have b := (MvPolynomial.mem_restrictDegree _ P k).mp (Y.adj.limit m p) u h
    exact Nat.add_le_add (b 0) (b 1)
  rcases comp m with zero|⟨Q,q,survive,repr⟩
  · have eq : Y.adj.W m = ⊥ := (Submodule.eq_bot_iff _).mpr zero
    exact le_trans (Submodule.finrank_mono eq.le) (by rw [finrank_bot]; exact Nat.zero_le _)
  have nq : Q ≠ 0 := fun e => survive (by rw [e]; exact dvd_zero _)
  have nc (c : ℚ) : f ≠ MvPolynomial.C c := fun e => by simp [e] at hd
  let N := 2*k/d+1
  let v := fun i : Fin N => g^i.val * Q
  let V := Submodule.span ℚ (Set.range v)
  have expand (P : R) (p : P ∈ Y.adj.W m) (i : ℕ)
      (bound : d*i+P.totalDegree ≤ 2*k) : g^i * P ∈ V := by
    induction P using WellFounded.induction (measure (fun A : R => A.totalDegree)).wf generalizing i with
    | h P ih =>
      by_cases z : P = 0
      · rw [z,mul_zero]; exact V.zero_mem
      have ii : i < N := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr
        (by rw [Nat.mul_comm]; exact (Nat.le_add_right _ _).trans bound))
      have basic : g^i * Q ∈ V := Submodule.subset_span (Set.mem_range_self (f := v) ⟨i,ii⟩)
      obtain ⟨a,ea⟩ := repr P p
      have base : ∃ c : E f, j f P = scalar f c * j f Q :=
        ⟨param f a,by rw [ea,map_mul,commute]⟩
      obtain ⟨c,hc⟩ := constantRestriction (nonconstant nc) nq (genericConstant nq base) Y.r
        (by simpa using survive)
      rw [map_natCast] at hc
      obtain ⟨H,e⟩ := hc
      have r : g^(i+1) * H ∈ V := by
        by_cases nh : H = 0
        · rw [nh,mul_zero]; exact V.zero_mem
        have h : H ∈ Y.adj.W m := by
          apply divide
          rw [← e,← MvPolynomial.smul_eq_C_mul]
          exact (Y.adj.W m).sub_mem p ((Y.adj.W m).smul_mem c q)
        have qdeg : Q.totalDegree ≤ P.totalDegree := by
          have ne : atBase f a ≠ 0 := left_ne_zero_of_mul (ea ▸ z : atBase f a * Q ≠ 0)
          rw [ea,MvPolynomial.totalDegree_mul_of_isDomain ne nq]
          omega
        have red : (P-MvPolynomial.C c*Q).totalDegree ≤ P.totalDegree := by
          rw [sub_eq_add_neg,← neg_mul,← map_neg]
          exact (MvPolynomial.totalDegree_add _ _).trans (max_le le_rfl
            ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using qdeg)))
        rw [e,MvPolynomial.totalDegree_mul_of_isDomain Y.genuine nh,R27Terminal63.degreeShift] at red
        apply ih H (show H.totalDegree < P.totalDegree by omega) h
        rw [Nat.mul_add,Nat.mul_one]
        unfold d at *
        omega
      have s := V.smul_mem c basic
      rw [MvPolynomial.smul_eq_C_mul] at s
      change P-MvPolynomial.C c*Q = g*H at e
      rw [sub_eq_iff_eq_add.mp e,mul_add,← mul_assoc,← pow_succ,mul_left_comm _ (MvPolynomial.C c)]
      exact V.add_mem r s
  have sub : Y.adj.W m ≤ V := by
    intro P p
    simpa using expand P p 0 (by simpa using deg P p)
  let _ : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range v)
  have bound := finrank_span_le_card (R := ℚ) (Set.range v)
  have msize : (Set.range v).toFinset = Finset.univ.image v := by ext; simp
  rw [msize] at bound
  exact (Submodule.finrank_mono sub).trans (bound.trans
    (Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_fin])))

def Jump (m : ℕ) : Prop :=
  let k := Y.adj.D*m
  (k+f.totalDegree+1)^2 < dimensionOfSections Y.G.π (tensorPow Y.bundle m) + (k+1)^2

/-- One intrinsic dimension jump suffices. No extension or compatibility
of a chosen sheaf isomorphism with a geometric residue map is used. -/
theorem onePower {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (hd : 0 < f.totalDegree) {m : ℕ} (hm : 0 < m) (large : Jump Y m) :
    RestrictionData Y.adj ∧ Simultaneous Y := by
  unfold Jump at large
  dsimp only at large
  rw [Y.adj.rank] at large
  have xl := large
  rw [← R27Terminal63.degreeShift f Y.r] at xl
  obtain ⟨H,n,h⟩ := Seat58.divisible (Y.adj.limit m) xl
  apply synchronize Y hs arc hd ⟨m,H,hm,n,h⟩
  by_contra fail
  have le := (composedRank Y hd (composedOfRankOne Y hd fail) m).trans
    (Nat.add_le_add_right (Nat.div_le_self _ _) _)
  have low : (Y.adj.D*m+1+1)^2 ≤ (Y.adj.D*m+f.totalDegree+1)^2 :=
    Nat.pow_le_pow_left (by omega) _
  nlinarith only [large,le,low]

theorem jumpIff (hd : 0 < f.totalDegree) {s t : ℝ} (hs : s < t)
    (ns : ¬ SingleParameter (cone s t) (value (liftRat f))) (arc : ArcPair s t (liftRat f)) :
    (∃ m : ℕ, 0 < m ∧ Jump Y m) ↔ Y.big := by
  constructor
  · rintro ⟨m,hm,h⟩
    have reg := domainRegular f _ ns
    exact fromSections Y.adj reg (Or.inl (restrictCross Y.adj reg (onePower Y hs arc hd hm h).1))
  rintro ⟨d,hdim,C,h⟩
  have he : d = 2 := by
    have eq := hdim.symm.trans Y.adj.dim
    exact_mod_cast eq
  subst d
  obtain ⟨j,hj,hl⟩ := (h.and_eventually (Filter.eventually_gt_atTop
    (C * (2*Y.adj.D*f.totalDegree + 2*f.totalDegree + f.totalDegree^2)))).exists
  exact ⟨j,lt_of_le_of_lt (Nat.zero_le _) hl,Seat58.width hl hj⟩

section Ruling
open Filter Seat54 Split55
open scoped Classical

private def signed (a : ℕ) : Finset ℤ := {(a:ℤ),-(a:ℤ)}
private theorem signedMem (a : ℤ) : a ∈ signed a.natAbs :=
  Finset.mem_insert.mpr ((Int.natAbs_eq a).imp_right Finset.mem_singleton.mpr)

private def slices (C : ℝ) (N j : ℕ) (F : ℤ → ℤ → ℝ) : Finset ℝ := by
  classical
  exact ((signed j) ×ˢ ((Finset.range ⌊C*N/(j:ℝ)^2⌋₊).biUnion fun k => signed (k+1))).image
    (fun z => F z.1 z.2)

private theorem sliceBound (C : ℝ) (hc : 0 < C) (N j : ℕ) (hj : 0 < j) (F : ℤ → ℤ → ℝ) :
    ((slices C N j F).card:ℝ) ≤ 8*C*N/j - 8*C*N/((j+1:ℕ):ℝ) := by
  classical
  have b (a : ℕ) : (signed a).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  let v := C*N/(j:ℝ)^2
  have q : (slices C N j F).card ≤ 2 * (⌊v⌋₊ * 2) := by
    unfold slices
    apply Finset.card_image_le.trans
    rw [Finset.card_product]
    apply Nat.mul_le_mul (b _)
    refine Finset.card_biUnion_le.trans ?_
    exact (Finset.sum_le_sum (fun k _ => b (k+1))).trans_eq (by simp [v])
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have j0 : (0:ℝ) < j := by positivity
  refine (Nat.cast_le (α := ℝ) |>.mpr q).trans ?_
  push_cast
  have l := Nat.floor_le (show 0 ≤ v by unfold v; positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l (by norm_num : (0:ℝ) ≤ 2))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold v
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ C*N by positivity) (sub_nonneg.mpr j1)]

private theorem inSlice {C : ℝ} {N : ℕ} {a b : ℤ} (ha : 0 < a.natAbs) (hb : b ≠ 0)
    (h : (a:ℝ)^2 * |(b:ℝ)| ≤ C*N) (F : ℤ → ℤ → ℝ) :
    F a b ∈ slices C N a.natAbs F := by
  classical
  have low : (b.natAbs:ℝ) ≤ C*N/(a.natAbs:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (a.natAbs:ℝ)^2)).mpr
    rw [Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs,sq_abs,mul_comm]
    exact h
  have le := Nat.le_floor low
  have bp := Int.natAbs_pos.mpr hb
  unfold slices
  apply Finset.mem_image.mpr
  refine ⟨(a,b),Finset.mem_product.mpr ⟨signedMem a,Finset.mem_biUnion.mpr
    ⟨b.natAbs-1,Finset.mem_range.mpr (by omega),?_⟩⟩,rfl⟩
  rw [Nat.sub_add_cancel bp]
  exact signedMem b

private theorem tailBound (C : ℝ) (hc : 0 < C) (F : ℤ → ℤ → ℝ)
    (H : ℕ) (hH : 0 < H) (N M : ℕ) :
    let T := (Finset.range M).biUnion fun i => slices C N (H+i) F
    (T.card:ℝ) ≤ 8*C*N/H := by
  classical
  intro T
  let W := fun i : ℕ => 8*C*N/((H+i:ℕ):ℝ)
  have b : ∀ m : ℕ, ∑ i ∈ Finset.range m, (W i - W (i+1)) = W 0 - W m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; ring
  apply le_trans (Nat.cast_le.mpr (show T.card ≤ ∑ i ∈ Finset.range M,
    (slices C N (H+i) F).card from Finset.card_biUnion_le))
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum (g := fun i => W i - W (i+1)) ?_).trans ?_
  · intro i _
    unfold W
    rw [← Nat.add_assoc]
    exact sliceBound C hc N _ (by omega) F
  rw [b]
  exact sub_le_self _ (by unfold W; positivity)

private theorem tiny {S : Set ℕ} (thin : Thin S) :
    ∀ᶠ N : ℕ in atTop, ∀ T : Finset ℕ, (∀ n ∈ T, n ∈ S ∧ n ≤ N) →
      (T.card:ℝ) < N/2 := by
  obtain ⟨K,e,_,_,he,h⟩ := thin
  have p : 0 < 1-e := by linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((tendsto_rpow_atTop p).eventually (eventually_gt_atTop (2*K))),
    eventually_gt_atTop 0] with N u v pn
  intro T ht
  have np : (0:ℝ) < N := by positivity
  change 2*K < (N:ℝ)^(1-e) at v
  rw [Real.rpow_sub np,Real.rpow_one,lt_div_iff₀ (by positivity : 0 < (N:ℝ)^e)] at v
  exact (u T fun n hn => ⟨(ht n hn).1,Nat.cast_le.mpr (ht n hn).2⟩).trans_lt (by linarith)

/-- A two-coordinate obstruction on the signed cone. The exceptional curve
may contain arbitrary small slices. The output map need not be injective. -/
theorem squareTail {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (C : ℝ) (hc : 0 < C) (F : ℤ → ℤ → ℝ)
    (tail : ∀ᶠ H : ℕ in atTop, ∃ B : R, B ≠ 0 ∧ ∀ n : ℕ, ∀ z ∈ cone s t,
      integerEvaluation f z = n → integerEvaluation B z ≠ 0 →
      ∃ a b : ℤ, H ≤ a.natAbs ∧ b ≠ 0 ∧ (a:ℝ)^2 * |(b:ℝ)| ≤ C*n ∧ F a b = n) : False := by
  classical
  obtain ⟨H,⟨B,nb,take⟩,large⟩ := (tail.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (16*C)))).exists
  have hp : (0:ℝ) < H := by linarith
  have hn : 0 < H := by exact_mod_cast hp
  let S := arcLevels s t f B
  obtain ⟨N,hN,pos⟩ := ((tiny (arcCutThin hs arc B nb)).and (eventually_gt_atTop 0)).exists
  let T := (Finset.range N).filter fun n => n ∉ S
  have lower : (N:ℝ)/2 < T.card := by
    have q := hN ((Finset.range N).filter fun n => n ∈ S)
      (fun n h => ⟨(Finset.mem_filter.mp h).2,(Finset.mem_range.mp (Finset.mem_filter.mp h).1).le⟩)
    have eq := Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun n => n ∈ S)
    rw [Finset.card_range] at eq
    have e : (((Finset.range N).filter fun n => n ∈ S).card:ℝ) + T.card = N :=
      by exact_mod_cast eq
    linarith
  have hit (n : ℕ) (h : n ∈ T) : ∃ a b : ℤ, H ≤ a.natAbs ∧ b ≠ 0 ∧
      (a:ℝ)^2 * |(b:ℝ)| ≤ C*n ∧ F a b = n := by
    obtain ⟨z,hz,he⟩ := arc.2.2 (show (n:ℝ) ∈ Set.range (Nat.cast : ℕ → ℝ) from ⟨n,rfl⟩)
    have e : integerEvaluation f z = n := by
      apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_natCast,← lifted_value]
      exact he
    exact take n z hz e fun bad => (Finset.mem_filter.mp h).2 ⟨z,hz,e,bad⟩
  choose! a b ha hb bd eq using hit
  let M := T.sup (fun n => (a n).natAbs) + 1
  have sub : T.image (Nat.cast : ℕ → ℝ) ⊆
      (Finset.range M).biUnion (fun i => slices C N (H+i) F) := by
    intro x hx
    obtain ⟨n,h,rfl⟩ := Finset.mem_image.mp hx
    have hnm : (a n).natAbs < M := Nat.lt_succ_of_le (Finset.le_sup
      (f := fun n => (a n).natAbs) h)
    have l := ha n h
    have le := Nat.cast_le (α := ℝ) |>.mpr (Finset.mem_range.mp (Finset.mem_filter.mp h).1).le
    refine Finset.mem_biUnion.mpr ⟨(a n).natAbs-H,Finset.mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_of_le l,← eq n h]
    exact inSlice (hn.trans_le l) (hb n h) ((bd n h).trans (mul_le_mul_of_nonneg_left le hc.le)) F
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Nat.cast_injective] at card
  have upper := (Nat.cast_le.mpr card).trans (tailBound C hc F H hn N M)
  have lt := (lt_div_iff₀ hp).mp (lower.trans_le upper)
  nlinarith only [lt,mul_lt_mul_of_pos_right large (by positivity : (0:ℝ)<N)]

private theorem cutoff (v u : R) (nv : ∀ c : ℚ, v ≠ MvPolynomial.C c)
    (nu : u ≠ 0) (D E H : ℕ) (hd : 0 < D) :
    ∃ B : R, B ≠ 0 ∧ ∀ (z : Plane) (a b : ℤ),
      (D:ℚ)*integerEvaluation v z = a → (E:ℚ)*integerEvaluation u z = b →
      integerEvaluation B z ≠ 0 → H ≤ a.natAbs ∧ b ≠ 0 ∨ E = 0 := by
  let T := Finset.Icc (-(H:ℤ)) (H:ℤ)
  let g := fun i : ℤ => v - MvPolynomial.C ((i:ℚ)/D)
  have nz (i : ℤ) : g i ≠ 0 := sub_ne_zero.mpr (nv _)
  refine ⟨u * ∏ i ∈ T, g i,mul_ne_zero nu (Finset.prod_ne_zero_iff.mpr fun i _ => nz i),?_⟩
  intro z a b eq eq' h
  by_cases e : E = 0
  · exact Or.inr e
  left
  simp only [integerEvaluation,evaluation,map_mul,map_prod] at h
  constructor
  · by_contra! lt
    apply h
    rw [Finset.prod_eq_zero (show a ∈ T from Finset.mem_Icc.mpr ⟨by omega,by omega⟩),mul_zero]
    unfold g
    rw [map_sub,MvPolynomial.eval_C,sub_eq_zero,eq_div_iff (by positivity : (D:ℚ) ≠ 0),mul_comm]
    exact eq
  intro z'
  rw [z',Int.cast_zero] at eq'
  have := (mul_eq_zero.mp eq').resolve_left (by exact_mod_cast e)
  exact h (mul_eq_zero.mpr (Or.inl this))

theorem noReducedRuling {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    {v u : R} (nv : ∀ c : ℚ, v ≠ MvPolynomial.C c) (nu : u ≠ 0)
    (A B : ℚ[X]) (ha : 2 ≤ A.natDegree) (hb : B.degree < A.degree)
    (form : f = atBase v A * u + atBase v B) : False := by
  obtain ⟨D,hd,d⟩ := clearBinary v
  obtain ⟨E,he,e⟩ := clearBinary u
  let P := A.map (algebraMap ℚ ℝ)
  let Q := B.map (algebraMap ℚ ℝ)
  have dp : 2 ≤ P.natDegree := by simpa [P] using ha
  have np : P ≠ 0 := fun z => by simp [z] at dp
  have pq : Q.degree < P.degree := by
    unfold P Q
    rw [degree_map,degree_map]
    exact hb
  have sq : ((X : ℝ[X])^2).degree ≤ P.degree := by
    rw [degree_X_pow,degree_eq_natDegree np]
    exact_mod_cast dp
  have Dp : (0:ℝ) < D := by positivity
  have Ep : (0:ℝ) < E := by positivity
  obtain ⟨C,hc,c⟩ := (isBigO_cobounded_of_degree_le sq).exists_pos
  obtain ⟨r,_,l⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (c.bound.and ((isLittleO_cobounded_of_degree_lt pq).bound
      (by positivity : (0:ℝ) < 1/(2*E))))
  let F := fun a b : ℤ => P.eval ((a:ℝ)/D) * ((b:ℝ)/E) + Q.eval ((a:ℝ)/D)
  apply squareTail hs arc ((D:ℝ)^2*C*(2*E)) (by positivity) F
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (r*D))] with H hH
  obtain ⟨J,nj,g⟩ := cutoff v u nv nu D E H hd
  refine ⟨J,nj,fun n z _ out off => ?_⟩
  obtain ⟨a,ea⟩ := d z
  obtain ⟨b,eb⟩ := e z
  obtain ⟨large,nz⟩ := (g z a b ea eb off).resolve_right he.ne'
  let x := (integerEvaluation v z:ℝ)
  have da : (a:ℝ) = D*x := by unfold x; exact_mod_cast ea.symm
  have eu : (b:ℝ)/E = integerEvaluation u z :=
    (div_eq_iff Ep.ne').mpr (by rw [mul_comm]; exact_mod_cast eb.symm)
  have dx : (a:ℝ)/D = x := (div_eq_iff Dp.ne').mpr (da.trans (mul_comm _ _))
  have iden : P.eval x * ((b:ℝ)/E) + Q.eval x = n := by
    have ev (p : ℚ[X]) : integerEvaluation (atBase v p) z = p.eval (integerEvaluation v z) :=
      baseEval v _ p
    have g' : integerEvaluation (atBase v A) z * integerEvaluation u z +
        integerEvaluation (atBase v B) z = n := by
      rw [form] at out
      simpa only [integerEvaluation,evaluation,map_mul,map_add] using out
    rw [ev,ev] at g'
    unfold P Q x
    rw [eu,real_eval,real_eval]
    exact_mod_cast g'
  refine ⟨a,b,large,nz,?_,by unfold F; rw [dx]; exact iden⟩
  have far : r ≤ ‖x‖ := by
    have t := hH.trans (Nat.cast_le (α := ℝ) |>.mpr large)
    rw [Nat.cast_natAbs,Int.cast_abs,da,abs_mul,abs_of_pos Dp,mul_comm r] at t
    rw [Real.norm_eq_abs]
    exact le_of_mul_le_mul_left t Dp
  obtain ⟨p,q⟩ := l far
  simp only [Real.norm_eq_abs,eval_pow,eval_X,abs_of_nonneg (sq_nonneg x)] at p q
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity : (0:ℝ)<2*E)] at q
  have first : (1:ℝ) ≤ |(b:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]; exact_mod_cast Int.natAbs_pos.mpr nz
  have eq : |P.eval x| * |(b:ℝ)| / E ≤ (n:ℝ) + |Q.eval x| := by
    rw [mul_div_assoc,← abs_of_pos Ep,← abs_div,← abs_mul,
      eq_sub_of_add_eq iden]
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using abs_sub (n:ℝ) (Q.eval x)
  have le : |P.eval x| * |(b:ℝ)| ≤ 2*(E:ℝ)*n := by
    nlinarith only [q,(div_le_iff₀ Ep).mp eq,le_mul_of_one_le_right (abs_nonneg (P.eval x)) first]
  rw [da,mul_pow,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p (abs_nonneg _))
    (sq_nonneg (D:ℝ))).trans ?_
  exact (show (D:ℝ)^2*(C*|P.eval x| * |(b:ℝ)|) = D^2*C*(|P.eval x| * |(b:ℝ)|) by ring).le.trans
    ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring))

/-- Remove the polynomial quotient once, then use the two signed grids.
No properness or sign guard on the entire plane is assumed. -/
theorem rulingSmall {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    {v u : R} (gen : Generates v u 1) (A B : ℚ[X]) (form : f = atBase v A * u + atBase v B) :
    A.natDegree < 2 := by
  obtain ⟨P,Q,h⟩ := coordinates gen
  let w := fun a b : ℚ => (evaluation P (a,b),evaluation Q (a,b))
  have vr (a b : ℚ) : evaluation v (w a b) = a := congrArg Prod.fst (h (a,b)).2
  have ur (a b : ℚ) : evaluation u (w a b) = b := congrArg Prod.snd (h (a,b)).2
  have nv (c : ℚ) : v ≠ MvPolynomial.C c := by
    intro e
    have t := vr (c+1) 0
    simp [e,evaluation] at t
  by_contra! ha
  have na : A ≠ 0 := fun z => by simp [z] at ha
  let J := B/A
  have nu : u + atBase v J ≠ 0 := by
    intro z
    have eq (b : ℚ) : b + J.eval 0 = 0 := by
      have e := congrArg (fun F : R => evaluation F (w 0 b)) z
      have i := baseEval v (w 0 b) J
      rw [vr] at i
      have j := ur 0 b
      simp only [evaluation,map_add,map_zero] at e i j
      rwa [j,i] at e
    linarith [eq 0,eq 1]
  apply noReducedRuling hs arc nv nu A (B%A) ha (degree_mod_lt B na)
  have eq := congrArg (atBase v) (EuclideanDomain.mod_add_div B A)
  rw [map_add,map_mul] at eq
  unfold J
  rw [form,← eq]; ring


theorem noRoot {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    {v u : R} (gen : Generates v u 1) {A B : ℚ[X]} (nz : A ≠ 0)
    (form : f = atBase v A * u + atBase v B) (r : ℚ) : A.eval r ≠ 0 := by
  intro root
  obtain ⟨P,Q,h⟩ := coordinates gen
  let w := fun a b : ℚ => (evaluation P (a,b),evaluation Q (a,b))
  have vr (a b : ℚ) : evaluation v (w a b) = a := congrArg Prod.fst (h (a,b)).2
  have ur (a b : ℚ) : evaluation u (w a b) = b := congrArg Prod.snd (h (a,b)).2
  obtain ⟨T,ht⟩ := dvd_iff_isRoot.mpr (show A.IsRoot r from root)
  obtain ⟨U,hu⟩ := X_sub_C_dvd_sub_C_eval (p := B) (a := r)
  have e : f - MvPolynomial.C (B.eval r) =
      (v - MvPolynomial.C r) * (atBase v T * u + atBase v U) := by
    have m := congrArg (atBase v) hu
    rw [map_sub,map_mul,map_sub,baseC,baseX,baseC] at m
    rw [form,ht,map_mul,map_sub,baseX,baseC,mul_add,← m]
    ring
  rcases (primeLevel hs arc (B.eval r)).irreducible.isUnit_or_isUnit e with left|right
  · have t := left.map (MvPolynomial.eval ![(w r 0).1,(w r 0).2])
    have h' : MvPolynomial.eval ![(w r 0).1,(w r 0).2] v = r := vr r 0
    simp [h'] at t
  obtain ⟨c,_,eq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp right
  have val (a b : ℚ) : T.eval a * b + U.eval a = c := by
    have z := congrArg (fun x : R => evaluation x (w a b)) eq
    have vt (p : ℚ[X]) : evaluation (atBase v p) (w a b) = p.eval a := by
      rw [baseEval,vr]
    have hb := ur a b
    simp only [evaluation,map_add,map_mul,MvPolynomial.eval_C] at vt hb z
    rwa [vt,vt,hb] at z
  have zero : T = 0 := Polynomial.funext fun a => by rw [eval_zero]; linarith [val a 0,val a 1]
  exact nz (by rw [ht,zero,mul_zero])

theorem rulingConstant {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    {v u : R} (gen : Generates v u 1) {A B : ℚ[X]} (nz : A ≠ 0)
    (form : f = atBase v A * u + atBase v B) : A.natDegree = 0 := by
  have bound := rulingSmall hs arc gen A B form
  by_contra ne
  have eq := eq_X_add_C_of_degree_eq_one
    (show A.degree = 1 by rw [degree_eq_natDegree nz,show A.natDegree = 1 by omega]; rfl)
  apply noRoot hs arc gen nz form (-(A.coeff 0) / A.leadingCoeff)
  have lc := leadingCoeff_ne_zero.mpr nz
  have v := congrArg (fun p : ℚ[X] => p.eval (-(A.coeff 0) / A.leadingCoeff)) eq
  simp only [eval_add,eval_mul,eval_X,eval_C,mul_div_cancel₀ _ lc,neg_add_cancel] at v
  exact v

/-- The ruling coordinate in either direction leaves only a polynomial
coordinate pair. This says nothing about a change of the lattice cone. -/
theorem straight {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    {v : R} (coord : Coordinate v f) : Generates v f 1 := by
  obtain ⟨u,A,B,nz,eq,gen⟩ := clearLine (lineOfCoordinate coord)
  have zero := rulingConstant hs arc gen nz eq
  let c := A.coeff 0
  have nc : c ≠ 0 := fun e => nz (by rw [eq_C_of_natDegree_eq_zero zero,show A.coeff 0 = 0 from e,map_zero])
  have rel : MvPolynomial.C c⁻¹ * (f - atBase v B) = u := by
    rw [eq,add_sub_cancel_right,eq_C_of_natDegree_eq_zero zero,baseC,← mul_assoc,
      ← map_mul,inv_mul_cancel₀ nc,map_one,one_mul]
  intro i
  obtain ⟨P,hp⟩ := gen i
  refine ⟨P.comp (C (C c⁻¹) * (X - C B)),?_⟩
  unfold atPair
  rw [coe_eval₂RingHom,eval₂_comp,eval₂_mul,eval₂_C,eval₂_sub,eval₂_X,eval₂_C,baseC,rel]
  exact hp

def Ruled (g : R) : Prop :=
  Nonempty (FibreRing g ≃ₐ[E g] Polynomial (E g)) ∨ ∃ v, Coordinate v g

def PlaneCoordinate (g : R) : Prop :=
  (∃ w, Generates g w 1) ∨ ∃ v, Generates v g 1

theorem rulingCoordinate {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (ruled : Ruled f) : PlaneCoordinate f := by
  rcases ruled with e|⟨v,coord⟩
  · obtain ⟨w,c⟩ := lineCoordinate (nonconstant (notConstant arc)) e.some
    obtain ⟨u,_,_,_,_,gen⟩ := clearLine (lineOfCoordinate c)
    exact Or.inl ⟨u,gen⟩
  exact Or.inr ⟨v,straight hs arc coord⟩

/-- A density obstruction independent of polynomial invertibility. Even if
the pair of grid readings determines just the value (not the original point),
their product cannot satisfy this height bound outside a fixed curve. -/
theorem noHeightProduct {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    {v u : R} (nv : ∀ c : ℚ, v ≠ MvPolynomial.C c) (nu : u ≠ 0)
    (G : ℝ → ℝ → ℝ)
    (actual : ∀ z : Plane, G (integerEvaluation v z) (integerEvaluation u z) =
      (integerEvaluation f z:ℝ))
    (J : R) (nj : J ≠ 0) (C : ℝ) (hc : 0 < C)
    (bound : ∀ z ∈ cone s t, integerEvaluation J z ≠ 0 →
      (integerEvaluation v z:ℝ)^2 * |(integerEvaluation u z:ℝ)| ≤ C * integerEvaluation f z) :
    False := by
  obtain ⟨D,hd,d⟩ := clearBinary v
  obtain ⟨E,he,e⟩ := clearBinary u
  let F := fun a b : ℤ => G ((a:ℝ)/D) ((b:ℝ)/E)
  apply squareTail hs arc ((D:ℝ)^2*E*C) (by positivity) F
  apply Eventually.of_forall
  intro H
  obtain ⟨B,nb,h⟩ := cutoff v u nv nu D E H hd
  refine ⟨B*J,mul_ne_zero nb nj,fun n z hz out off => ?_⟩
  obtain ⟨a,ea⟩ := d z
  obtain ⟨b,eb⟩ := e z
  have both : integerEvaluation B z * integerEvaluation J z ≠ 0 := by
    simpa only [integerEvaluation,evaluation,map_mul] using off
  obtain ⟨large,ne⟩ := (h z a b ea eb (left_ne_zero_of_mul both)).resolve_right he.ne'
  have da : (a:ℝ) = D*(integerEvaluation v z:ℝ) := by exact_mod_cast ea.symm
  have eb' : (b:ℝ) = E*(integerEvaluation u z:ℝ) := by exact_mod_cast eb.symm
  refine ⟨a,b,large,ne,?_,?_⟩
  · have le := bound z hz (right_ne_zero_of_mul both)
    rw [out,Rat.cast_natCast] at le
    rw [da,eb',mul_pow,abs_mul,abs_of_pos (by positivity : (0:ℝ) < E)]
    convert mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ (D:ℝ)^2*E) using 1 <;> ring
  unfold F
  rw [da,eb',mul_div_cancel_left₀ _ (by positivity : (D:ℝ) ≠ 0),
    mul_div_cancel_left₀ _ (by positivity : (E:ℝ) ≠ 0),actual,out,Rat.cast_natCast]

/-- The last nonlinear shear needs only a linear bound in the cubic case,
or a square bound in the quadratic case. Both bounds are on the signed cone.
No polynomial inverse is needed at this stage. -/
def LastStep (s t : ℝ) (f : R) : Prop :=
  ∃ (u v : R) (p : ℚ[X]) (C : ℝ),
    (∀ a : ℚ, u ≠ MvPolynomial.C a) ∧ (∀ a : ℚ, v ≠ MvPolynomial.C a) ∧
    0 < C ∧ f = v + atBase u p ∧ 2 ≤ p.natDegree ∧
    ((3 ≤ p.natDegree ∧ ∀ z ∈ cone s t,
      |(integerEvaluation v z:ℝ)| ≤ C * (1 + |(integerEvaluation u z:ℝ)|)) ∨
    (∀ z ∈ cone s t,
      (integerEvaluation v z:ℝ)^2 ≤ C * (1 + |(integerEvaluation u z:ℝ)|)))

theorem noLastStep {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f)) :
    ¬ LastStep s t f := by
  rintro ⟨u,v,p,C,nu,nv,hc,form,hp,bound⟩
  obtain ⟨D,hd,d⟩ := clearBinary u
  let P := p.map (algebraMap ℚ ℝ)
  let x := fun z => (integerEvaluation u z:ℝ)
  let y := fun z => (integerEvaluation v z:ℝ)
  let out := fun z => (integerEvaluation f z:ℝ)
  have eq (z) : y z + P.eval (x z) = out z := by
    have e : integerEvaluation f z = integerEvaluation v z + p.eval (integerEvaluation u z) := by
      rw [form]
      unfold integerEvaluation
      rw [← baseEval]
      exact map_add _ _ _
    unfold out y P x
    rw [real_eval,e,Rat.cast_add]
  have dp : 2 ≤ P.natDegree := by simpa [P] using hp
  have np : P ≠ 0 := fun e => by simp [e] at dp
  have deg : (X : ℝ[X]).degree < P.degree := by
    rw [degree_X,degree_eq_natDegree np]; exact_mod_cast (show 1 < P.natDegree from dp)
  let A := 2*C+1
  have ha : 0 < A := by unfold A; positivity
  have linear (z) (hz : z ∈ cone s t) (hx : 1 ≤ |x z|) : |y z| ≤ A * |x z| := by
    rcases bound with ⟨_,h⟩|h
    · have e : |y z| ≤ C*(1+|x z|) := h z hz
      unfold A
      nlinarith
    have e : (y z)^2 ≤ C*(1+|x z|) := h z hz
    unfold A
    nlinarith [sq_abs (y z),sq_nonneg (|y z|-1)]
  obtain ⟨r,_,small⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    ((isLittleO_cobounded_of_degree_lt deg).bound (by positivity : (0:ℝ)<1/(2*A)))
  have unz : u ≠ 0 := fun e => nu 0 (by rw [e,map_zero])
  have vnz : v ≠ 0 := fun e => nv 0 (by rw [e,map_zero])
  have estimates (k : ℕ) (hk : k ≤ P.natDegree) :
      ∃ (J : R) (K : ℝ), J ≠ 0 ∧ 0 < K ∧ ∀ z ∈ cone s t, integerEvaluation J z ≠ 0 →
        1 ≤ |x z| ∧ |x z|^k ≤ K * out z := by
    have e : ((X : ℝ[X])^k).degree ≤ P.degree := by
      rw [degree_X_pow,degree_eq_natDegree np]; exact_mod_cast hk
    obtain ⟨B,hb,b⟩ := (isBigO_cobounded_of_degree_le e).exists_pos
    obtain ⟨R₀,_,l⟩ := hasBasis_cobounded_norm.eventually_iff.mp b.bound
    let M := max 1 (max r R₀)
    obtain ⟨H,hH⟩ := exists_nat_gt (M*D)
    obtain ⟨J,nj,h⟩ := cutoff u 1 nu one_ne_zero D 1 H hd
    refine ⟨J,2*B,nj,by positivity,fun z hz off => ?_⟩
    obtain ⟨a,ea⟩ := d z
    have large := ((h z a 1 ea (by simp [integerEvaluation,evaluation]) off).resolve_right
      one_ne_zero).1
    have da : (a:ℝ) = D*x z := by unfold x; exact_mod_cast ea.symm
    have big : M ≤ |x z| := by
      have t := hH.le.trans (Nat.cast_le (α := ℝ) |>.mpr large)
      rw [Nat.cast_natAbs,Int.cast_abs,da,abs_mul,abs_of_pos (by positivity : (0:ℝ) < D),
        mul_comm M] at t
      exact le_of_mul_le_mul_left t (by positivity : (0:ℝ) < D)
    obtain ⟨one,far⟩ := max_le_iff.mp big
    rw [← Real.norm_eq_abs] at far
    have m := small (max_le_iff.mp far).1
    have n := l (max_le_iff.mp far).2
    simp only [Real.norm_eq_abs,eval_pow,eval_X,abs_pow] at m n
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity : (0:ℝ)<2*A)] at m
    have pos : 0 ≤ out z := by
      obtain ⟨i,hi⟩ := arc.1 hz
      change (i:ℝ) = value (liftRat f) z at hi
      rw [lifted_value] at hi
      unfold out
      rw [← hi]; positivity
    have sub : |P.eval (x z)| ≤ out z + |y z| := by
      rw [show P.eval (x z) = out z - y z from by linarith [eq z]]
      simpa only [abs_of_nonneg pos] using abs_sub (out z) (y z)
    have lim : |P.eval (x z)| ≤ 2*out z := by linarith [linear z hz one]
    exact ⟨one,n.trans ((mul_le_mul_of_nonneg_left lim hb.le).trans_eq (by ring))⟩
  rcases bound with ⟨three,h⟩|h
  · obtain ⟨J,K,nj,hk,b⟩ := estimates 3 (by simpa [P] using three)
    apply noHeightProduct hs arc nu vnz (fun a b => b + P.eval a) eq J nj
      (2*C*K) (by positivity)
    intro z hz off
    obtain ⟨one,le⟩ := b z hz off
    have e : |y z| ≤ 2*C*|x z| := by
      have e' : |y z| ≤ C*(1+|x z|) := h z hz
      nlinarith
    change (x z)^2*|y z| ≤ 2*C*K*out z
    rw [← sq_abs]
    exact (mul_le_mul_of_nonneg_left e (sq_nonneg |x z|)).trans
      ((show |x z|^2 * (2*C*|x z|) = 2*C*|x z|^3 by ring).le.trans
        ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring)))
  obtain ⟨J,K,nj,hk,b⟩ := estimates 2 dp
  apply noHeightProduct hs arc nv unz (fun a b => a + P.eval b) eq J nj (2*C*K) (by positivity)
  intro z hz off
  obtain ⟨one,le⟩ := b z hz off
  have e : (y z)^2 ≤ 2*C*|x z| := by
    have e' : (y z)^2 ≤ C*(1+|x z|) := h z hz
    nlinarith
  change (y z)^2*|x z| ≤ 2*C*K*out z
  exact (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans
    ((show 2*C*|x z| * |x z| = 2*C*|x z|^2 by ring).le.trans
      ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring)))

end Ruling

/-- Open geometry is restricted to the complement of the numerical case.
No split exclusion, double-support value or section on a closed fibre is
requested here. Only the two exact obstructions to the specialization argument
can trigger the residual request. -/
def Remaining (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → RigidPole z.fixed ∨ Composed z.fixed →
      Vertical f ∨ (Ruled f ∧ (PlaneCoordinate f → LastStep s t f))

theorem sector (tails : Tails) (work : Remaining tails) :
    R27Smooth62.SectorWork target (sectorT further (endGoal tails)) := by
  intro s t f hst hd hi hu ns arc z P cl ge cmp sm
  by_cases h : Margins z.fixed
  · exact Or.inl (Or.inl (degreeBranch z.fixed hst arc hd h).1)
  have pos : 0 < f.totalDegree := by omega
  by_cases bad : RigidPole z.fixed ∨ Composed z.fixed
  · have alt := work s t f hst hd hi hu ns arc cl ge cmp sm h bad
    exact Or.inr (twoOfVertical hst arc (alt.resolve_right fun h =>
      noLastStep hst arc (h.2 (rulingCoordinate hst arc h.1))))
  have sup : PoleSupply z.fixed := by
    by_contra fail
    exact bad (Or.inl ((rigidIff z.fixed).mpr fail))
  have pair : GenericPair z.fixed := by
    by_contra fail
    exact bad (Or.inr (composedOfRankOne z.fixed pos fail))
  exact Or.inl (Or.inl (synchronize z.fixed hst arc pos
    ((poleCriterion z.fixed pos).mpr sup) pair).1)


/-- This equivalence uses dimension only on the return path. Both outputs
on the right come from the chart system of the selected object. -/
theorem sharpen {s t : ℝ} (hs : s < t) (hd : 0 < f.totalDegree)
    (ns : ¬ SingleParameter (cone s t) (value (liftRat f))) (arc : ArcPair s t (liftRat f)) :
    (Sections Y ∨ Two f) ↔ RestrictionData Y.adj ∧ Simultaneous Y := by
  refine ⟨fun given => ?_,fun h => Or.inl (Or.inl h.1)⟩
  have reg := domainRegular f _ ns
  have sec := given.resolve_right fun two => sectorExchange arc (exchanged reg two)
  have big : Y.big := fromSections Y.adj reg (sec.imp_left (restrictCross Y.adj reg))
  obtain ⟨m,hm,h⟩ := (jumpIff Y hd hs ns arc).mpr big
  exact onePower Y hs arc hd hm h

theorem noObstruction {s t : ℝ} (hs : s < t) (hd : 2 < f.totalDegree)
    (ns : ¬ SingleParameter (cone s t) (value (liftRat f))) (arc : ArcPair s t (liftRat f))
    (given : Sections Y ∨ Two f) : ¬ (RigidPole Y ∨ Composed Y) := by
  have pos : 0 < f.totalDegree := by omega
  obtain ⟨⟨a,_,H,_,_,ha,hn,k,_⟩,⟨m,_,u,v,_,_,_,survive,_,ind⟩⟩ :=
    (sharpen Y hs pos ns arc).mp given
  rintro (rigid|comp)
  · exact (rigidIff Y).mp rigid ((poleCriterion Y pos).mp ⟨a,H,ha,hn,k⟩)
  apply rankOneOfComposed Y comp
  exact ⟨m,u,v,fun z => survive (by unfold closedRead; rw [z,map_zero]),ind⟩

theorem exactResidual (tails : Tails) :
    Remaining tails ↔ R27Smooth62.SectorWork target (sectorT further (endGoal tails)) := by
  refine ⟨sector tails,?_⟩
  intro work s t f hst hd hi hu ns arc z P cl ge cmp sm _ bad
  exact (noObstruction z.fixed hst hd ns arc (work s t f hst hd hi hu ns arc cl ge cmp sm) bad).elim

theorem application (tv : TVSpec) (tails : Tails) (work : Remaining tails)
    (planes : R27Smooth62.PlaneWork target (planeT further (endGoal tails))) :
    PolynomialValues.Statement :=
  R27Canonical64.application tv tails (sector tails work) planes
end R27Sector65
