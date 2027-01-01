import Frozen

-- Compression by multiplicities, with the actual binomial bound in (2).
private theorem powerExpansion {I : Type} [Fintype I] {S : Set (I → ℚ)}
    {x : I → ℚ} (hx : x ∈ OAI.LinearAlgebra.SpectralBooks.affineZariskiClosure S) (m : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (a : J → ℚ) (u : J → S),
      Fintype.card J ≤ (Fintype.card I + m - 1).choose m ∧
        ∑ j, a j • OAI.LinearAlgebra.SpectralBooks.coordinatePower m (u j).val =
          OAI.LinearAlgebra.SpectralBooks.coordinatePower m x := by
  classical
  let v (y : S) := OAI.LinearAlgebra.SpectralBooks.coordinatePower m y.val
  obtain ⟨J, u, -, span, lin⟩ := exists_linearIndependent' ℚ v
  let inst : Fintype J := @Fintype.ofFinite J lin.finite
  have mem := OAI.LinearAlgebra.SpectralBooks.coordinatePower_mem_span_of_closure hx m
  rw [Set.image_eq_range] at mem
  change OAI.LinearAlgebra.SpectralBooks.coordinatePower m x ∈ Submodule.span ℚ (Set.range v) at mem
  rw [← span] at mem
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
  refine ⟨J, inferInstance, a, u, ?_, ha⟩
  let count (w : Fin m → I) : Sym I m := ⟨↑(List.ofFn w), by simp⟩
  let g (j : J) (s : Sym I m) := (s.val.map (u j).val).prod
  have heq : (LinearMap.funLeft ℚ ℚ count) ∘ g = v ∘ u := by
    funext j w
    change (Multiset.map (u j).val (↑(List.ofFn w) : Multiset I)).prod =
      ∏ i, (u j).val (w i)
    rw [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn]
    rfl
  have small : LinearIndependent ℚ g :=
    LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ count) (heq.symm ▸ lin)
  simpa only [Module.finrank_pi, Sym.card_sym_eq_choose] using small.fintype_card_le_finrank

private theorem logCount {s d m : ℕ} (hd : 0 < d) (hs : s ≤ (d + m - 1).choose m) :
    Real.log s ≤ ((d - 1 : ℕ) : ℝ) * Real.log ((m : ℝ) + 1) := by
  rw [show d + m - 1 = m + (d - 1) by omega, Nat.choose_symm_add] at hs
  have h := hs.trans (Nat.choose_add_le_add_one_pow m (d - 1))
  rw [← Real.log_pow]
  rcases s with _ | s
  · rw [Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (one_le_pow₀ (by simp))
  · exact Real.log_le_log (by positivity) (by exact_mod_cast h)

-- Send the exponent to infinity with the format, price and width held fixed.
private theorem removeOverhead {x y c : ℝ}
    (h : ∀ m : ℕ, (m : ℝ) * x ≤ (m : ℝ) * y + c * Real.log ((m : ℝ) + 1)) :
    x ≤ y := by
  have ht : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hl : Filter.Tendsto (fun m : ℕ => c * Real.log ((m : ℝ) + 1) / m)
      Filter.atTop (nhds 0) := by
    have hu := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp ht).const_mul c
    simpa [Function.comp_def, mul_div_assoc] using hu
  by_contra! hxy
  obtain ⟨m, hm, hm'⟩ := ((Filter.eventually_gt_atTop 0).and
    (hl.eventually (gt_mem_nhds (sub_pos.mpr hxy)))).exists
  have hh := (div_lt_iff₀ (show 0 < (m : ℝ) by positivity)).mp hm'
  linarith [h m]

private theorem powerPrice {P : Type} (p : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF P ℚ)
    (B : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box P) (u : B.I → ℚ) (m : ℕ) :
    p ((B ^ m).tensor (OAI.LinearAlgebra.SpectralBooks.coordinatePower m u)) = m • p (B.tensor u) := by
  rw [← p.pow]
  have hv : OAI.LinearAlgebra.SpectralBooks.coordinatePower m u = ((B.tensor u) ^ m).val := by
    funext i
    exact (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.pow_val (B.tensor u) m i).symm
  rw [hv]
  rfl

private theorem closurePrice {P : Type} (p : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF P ℚ)
    (hp : p.Triv) {B : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box P} {Z : Finset P} (hb : B.On Z)
    [Nonempty B.I] {S : Set (B.I → ℚ)} {x : B.I → ℚ}
    (hx : x ∈ OAI.LinearAlgebra.SpectralBooks.affineZariskiClosure S) {X Y : ℝ}
    (target : p (B.tensor x) = ↑X) (bound : ∀ u ∈ S, p (B.tensor u) ≤ ↑Y) :
    X ≤ Y := by
  classical
  let inst : Fintype B.I := Fintype.ofFinite _
  apply removeOverhead (c := p.width Z * ((Fintype.card B.I - 1 : ℕ) : ℝ))
  intro m
  obtain ⟨J, ft, a, u, size, expansion⟩ := powerExpansion hx m
  let v : J → (B ^ m).I → ℚ := fun j => a j • OAI.LinearAlgebra.SpectralBooks.coordinatePower m (u j).val
  have term (j : J) : p ((B ^ m).tensor (v j)) ≤ ↑((m : ℝ) * Y) := by
    by_cases hj : a j = 0
    · simp [v, hj]
    change p (a j • (B ^ m).tensor (OAI.LinearAlgebra.SpectralBooks.coordinatePower m (u j).val)) ≤ _
    rw [p.apply_smul, hp, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.LogVal.trivial_of_ne hj,
      zero_add, powerPrice, ← nsmul_eq_mul, WithBot.coe_nsmul]
    exact nsmul_le_nsmul_right (bound _ (u j).property) m
  have hh := p.finsum_le (hb.pow m) v term
  have eq : ∑ j, v j = OAI.LinearAlgebra.SpectralBooks.coordinatePower m x := expansion
  rw [finsum_eq_sum_of_fintype, eq, powerPrice, target, ← WithBot.coe_nsmul,
    nsmul_eq_mul, ← WithBot.coe_add, WithBot.coe_le_coe, Nat.card_eq_fintype_card] at hh
  rw [mul_assoc (p.width Z)]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (logCount Fintype.card_pos size) (p.width_nonneg Z)))

-- Pair the two ports of each edge. Agreement at each site is preserved in
-- both directions, even if several ports are at the same site.
private theorem wirePrice {P E : Type} [Fintype E] (p : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF P ℚ)
    (x : E × Bool → P) (n : ℕ) [Nonempty (Fin n)] :
    p ((OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box.legs x (fun _ => Fin n)).tensor
        (OAI.Hierarchy.equalityWireRaw E ℚ n).coeff) =
      ↑(∑ e, p.dist (x (e, false)) (x (e, true)) * Real.log n) := by
  let pair : (E × Bool → Fin n) ≃ (E → Fin n × Fin n) :=
    { toFun := fun u e => (u (e, false), u (e, true))
      invFun := fun v i => if i.2 then (v i.1).2 else (v i.1).1
      left_inv := by intro u; funext ⟨e, z⟩; cases z <;> rfl
      right_inv := fun _ => rfl }
  let wires (e : E) := OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ (x (e, false)) (x (e, true)) (Fin n)
  let T := (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box.legs x (fun _ => Fin n)).tensor
        (OAI.Hierarchy.equalityWireRaw E ℚ n).coeff
  have hi : Nonempty (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.Iso T
      (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.pi wires)) := by
    refine ⟨⟨⟨pair, ?_⟩, ?_⟩⟩
    · intro z i j
      constructor
      · rintro h ⟨e, b⟩
        cases b
        · exact (h e).1
        · exact (h e).2
      · exact fun h e => ⟨h (e, false), h (e, true)⟩
    · intro i
      rw [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.pi_val, finprod_eq_prod_of_fintype]
      change (∏ e, (wires e).val (pair i e)) =
        ∏ e, if i (e, false) = i (e, true) then (1 : ℚ) else 0
      apply Finset.prod_congr rfl
      intro e _
      exact OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire_val _ _ (Fin n) (pair i e)
  obtain ⟨iso⟩ := hi
  change p T = _
  rw [p.iso iso, p.pi, finsum_eq_sum_of_fintype, WithBot.coe_sum]
  apply Finset.sum_congr rfl
  intro e _
  unfold wires
  rw [p.wire, Nat.card_fin]

private theorem antipodalDist {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (v : P) :
    dist v (-v) = 2 * ‖v‖ := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, Real.norm_of_nonneg (by norm_num)]

private theorem targetPrice (G : OAI.Hierarchy.IncidenceGraph)
    (p : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (EuclideanSpace ℝ (Fin (Fintype.card G.E))) ℚ)
    (hd : p.dist = dist) (n : ℕ) [Nonempty (Fin n)] :
    p ((OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box.legs G.orthogonalSite (fun _ => Fin n)).tensor
      (OAI.Hierarchy.equalityWireRaw G.E ℚ n).coeff) =
        ↑(2 * (Fintype.card G.E : ℝ) * Real.log n) := by
  rw [wirePrice, hd]
  simp only [G.orthogonalSite_antipodal, antipodalDist, G.orthogonalSite_unit, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  ring

-- Expand a matrix through a label alphabet whose size is its rank.
private theorem columnExpansion {A D : Type} [Fintype A] [Fintype D] (M : Matrix A D ℚ) :
    ∃ (L : A → Fin M.rank → ℚ) (R : D → Fin M.rank → ℚ),
      ∀ a d, M a d = ∑ k, L a k * R d k := by
  let W := Submodule.span ℚ (Set.range M.col)
  let basis := Module.finBasisOfFinrankEq ℚ W M.rank_eq_finrank_span_cols.symm
  let col (d : D) : W := ⟨M.col d, Submodule.subset_span ⟨d, rfl⟩⟩
  refine ⟨fun a k => (basis k).val a, fun d k => basis.repr (col d) k, fun a d => ?_⟩
  have h := congrArg (fun v : W => v.val a) (basis.sum_repr (col d))
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm, Matrix.col_apply, col] using h.symm

private def sideSites {P I : Type} [DecidableEq I] (U : Finset I) (z w : P) (i : I) : P :=
  if i ∈ U then z else w

-- Both side matrices act by a single separable kernel on a wire.
private theorem rankWire {P I : Type} [Fintype I] [DecidableEq I]
    (U : Finset I) (z w : P) (n : ℕ) (T : (I → Fin n) → ℚ) :
    (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box.legs (sideSites U z w) (fun _ => Fin n)).tensor T ≤
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ z w
        (Fin (OAI.Hierarchy.ABPFirstCut.flatten (τ := fun _ => Fin n) U T).rank) := by
  classical
  let M := OAI.Hierarchy.ABPFirstCut.flatten (τ := fun _ => Fin n) U T
  obtain ⟨L, R, fac⟩ := columnExpansion M
  let W := OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ z w (Fin M.rank)
  let B := OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box.legs (sideSites U z w) (fun _ => Fin n)
  let left (s : W.I × B.I) := L (OAI.Hierarchy.ABPFirstCut.restrictIn U s.2) s.1.1
  let right (s : W.I × B.I) := R (OAI.Hierarchy.ABPFirstCut.restrictOut U s.2) s.1.2
  have hl : (W.fmt.prod B.fmt).Local z left := by
    intro i j hij
    have eq : OAI.Hierarchy.ABPFirstCut.restrictIn U i.2 = OAI.Hierarchy.ABPFirstCut.restrictIn U j.2 := by
      funext a
      exact hij.2 a.val (ite_eq_left a.property)
    exact congrArg₂ L eq (hij.1.1 rfl)
  have hr : (W.fmt.prod B.fmt).Local w right := by
    intro i j hij
    have eq : OAI.Hierarchy.ABPFirstCut.restrictOut U i.2 = OAI.Hierarchy.ABPFirstCut.restrictOut U j.2 := by
      funext a
      exact hij.2 a.val (ite_eq_right a.property)
    exact congrArg₂ R eq (hij.1.2 rfl)
  let K : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ker W.toBox B ℚ :=
    ⟨fun i j => left (i, j) * right (i, j), hl.sep.mul hr.sep⟩
  refine ⟨K, ?_⟩
  funext a
  change (∑ᶠ i : Fin M.rank × Fin M.rank,
    (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ z w (Fin M.rank)).val i *
    (L (OAI.Hierarchy.ABPFirstCut.restrictIn U a) i.1 * R (OAI.Hierarchy.ABPFirstCut.restrictOut U a) i.2)) = T a
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine Eq.trans ?_
    ((fac (OAI.Hierarchy.ABPFirstCut.restrictIn U a) (OAI.Hierarchy.ABPFirstCut.restrictOut U a)).symm.trans ?_)
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire_val]
    · intro j _ h
      simp [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire_val, Ne.symm h]
  have eq : OAI.Hierarchy.ABPFirstCut.join U
      (OAI.Hierarchy.ABPFirstCut.restrictIn U a) (OAI.Hierarchy.ABPFirstCut.restrictOut U a) = a := by
    funext i
    simp [OAI.Hierarchy.ABPFirstCut.join, OAI.Hierarchy.ABPFirstCut.restrictIn, OAI.Hierarchy.ABPFirstCut.restrictOut]
  exact congrArg T eq

private theorem rankPrice {P I : Type} [Fintype I] [DecidableEq I]
    (p : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF P ℚ) (hp : p.Triv) (U : Finset I) (z w : P)
    (n t : ℕ) (T : (I → Fin n) → ℚ)
    (ht : (OAI.Hierarchy.ABPFirstCut.flatten (τ := fun _ => Fin n) U T).rank ≤ t) :
    p ((OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box.legs (sideSites U z w) (fun _ => Fin n)).tensor T) ≤
      ↑(p.dist z w * Real.log t) := by
  refine (hp.monotone (rankWire U z w n T)).trans ?_
  let r := (OAI.Hierarchy.ABPFirstCut.flatten (τ := fun _ => Fin n) U T).rank
  change p (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ z w (Fin r)) ≤ _
  cases isEmpty_or_nonempty (Fin r) with
  | inl he =>
    rw [(p.eq_bot_iff _).mpr (by
      rw [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire_nz_iff]
      exact not_nonempty_iff.mpr he)]
    exact bot_le
  | inr hn =>
    rw [p.wire, Nat.card_fin, WithBot.coe_le_coe]
    have pos : 0 < r := Fin.pos_iff_nonempty.mpr hn
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by exact_mod_cast ht : (r : ℝ) ≤ t)) (p.dist_nonneg z w)

private theorem movePrice {P I : Type} [Fintype I] [DecidableEq I] [Dist P]
    (p : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF P ℚ) (hp : p.Triv) (hd : p.dist = dist)
    (x : I → P) (U : Finset I) (z w : P) (n t : ℕ) (T : (I → Fin n) → ℚ)
    (ht : (OAI.Hierarchy.ABPFirstCut.flatten (τ := fun _ => Fin n) U T).rank ≤ t) :
    p ((OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box.legs x (fun _ => Fin n)).tensor T) ≤
      ↑(dist z w * Real.log t + (∑ i, dist (sideSites U z w i) (x i)) * Real.log n) := by
  have h := p.teleport (A := fun _ => Fin n) (x := sideSites U z w) (y := x)
    (f := OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Format.legs (sideSites U z w))
    (g := OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Format.legs x)
    id Function.injective_id (fun _ _ _ ha => ha) (fun _ _ _ ha => ha) T
  have pre := rankPrice p hp U z w n t T ht
  rw [hd] at pre
  rw [hd, Nat.card_fin, finsum_eq_sum_of_fintype, ← Finset.sum_mul] at h
  rw [WithBot.coe_add]
  exact h.trans (add_le_add pre le_rfl)

-- Sum the tangent bound for the distance at each unit site. The pairing
-- with the outside is the negative of the pairing with the inside.
private theorem transportBound {P I : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [Fintype I] [DecidableEq I] (x : I → P) (unit : ∀ i, ‖x i‖ = 1)
    (balance : ∑ i, x i = 0) (U : Finset I) (z : P) :
    ∑ i, dist (sideSites U z (-z) i) (x i) ≤
      (Fintype.card I : ℝ) * (1 + ‖z‖ ^ 2 / 2) - 2 * inner ℝ z (∑ i ∈ U, x i) := by
  have per (i : I) :
      dist (sideSites U z (-z) i) (x i) ≤ 1 + ‖z‖ ^ 2 / 2 -
        (2 * (if i ∈ U then inner ℝ z (x i) else 0) - inner ℝ z (x i)) := by
    let y := sideSites U z (-z) i
    have normy : ‖y‖ = ‖z‖ := by unfold y sideSites; split <;> simp
    have pair : 2 * (if i ∈ U then inner ℝ z (x i) else 0) - inner ℝ z (x i) =
        inner ℝ y (x i) := by
      unfold y sideSites
      split
      · ring
      · rw [inner_neg_left]; ring
    rw [pair, dist_eq_norm]
    have h := norm_sub_sq_real y (x i)
    rw [unit, normy] at h
    change ‖y - x i‖ ≤ _
    linarith [sq_nonneg (‖y - x i‖ - 1)]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => per i)).trans
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
    ← inner_sum, ← inner_sum, balance, inner_zero_right, sub_zero]

private theorem placeCut {P I : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [Fintype I] [DecidableEq I] (x : I → P) (unit : ∀ i, ‖x i‖ = 1)
    (balance : ∑ i, x i = 0) (U : Finset I) {r c : ℝ} (hr : 0 < r)
    (load : r ≤ ‖∑ i ∈ U, x i‖) (hc : 0 ≤ c) :
    ∃ z : P, ‖z‖ = c ∧ ∑ i, dist (sideSites U z (-z) i) (x i) ≤
      (Fintype.card I : ℝ) * (1 + c ^ 2 / 2) - 2 * c * r := by
  let q := ∑ i ∈ U, x i
  have hn : 0 < ‖q‖ := hr.trans_le load
  let z := (c / ‖q‖) • q
  have normz : ‖z‖ = c := by
    rw [show z = (c / ‖q‖) • q from rfl, norm_smul, Real.norm_of_nonneg (div_nonneg hc hn.le)]
    exact div_mul_cancel₀ c hn.ne'
  have pair : inner ℝ z q = c * ‖q‖ := by
    unfold z
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc, div_mul_cancel₀ _ hn.ne']
  refine ⟨z, normz, (transportBound x unit balance U z).trans ?_⟩
  rw [normz, pair, ← mul_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left load (by positivity)) _

private noncomputable def portCut (G : OAI.Hierarchy.IncidenceGraph) (U : Finset G.V) :
    Finset (G.E × Bool) := by
  classical
  exact OAI.Hierarchy.ABPFirstCut.legsOfCut G.portOwner U

private theorem graphLoad (G : OAI.Hierarchy.IncidenceGraph) (U : Finset G.V)
    (b : ℕ) (cross : b ≤ (G.boundaryEdges U).card) :
    Real.sqrt b ≤ ‖∑ i ∈ portCut G U, G.orthogonalSite i‖ := by
  classical
  have h := G.norm_orthogonal_cut U (show (0 : ℝ) ≤ 1 by norm_num)
  simp only [one_smul, one_mul] at h
  rw [portCut, OAI.Hierarchy.ABPFirstCut.legsOfCut, h]
  exact Real.sqrt_le_sqrt (by exact_mod_cast cross)

private theorem cutTerm (G : OAI.Hierarchy.IncidenceGraph) [DecidableEq (G.E × Bool)]
    (p : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (EuclideanSpace ℝ (Fin (Fintype.card G.E))) ℚ)
    (hp : p.Triv) (hd : p.dist = dist) (U : Finset G.V) (b n t : ℕ)
    (hb : 0 < Real.sqrt b) (cross : b ≤ (G.boundaryEdges U).card)
    (T : (G.E × Bool → Fin n) → ℚ)
    (ht : (OAI.Hierarchy.ABPFirstCut.flatten (τ := fun _ => Fin n) (portCut G U) T).rank ≤ t)
    (c : ℝ) (hc : 0 ≤ c) :
    p ((OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box.legs G.orthogonalSite (fun _ => Fin n)).tensor T) ≤
      ↑(2 * (Fintype.card G.E : ℝ) * Real.log n +
        (Fintype.card G.E : ℝ) * Real.log n * c ^ 2 -
        2 * c * (Real.sqrt b * Real.log n - Real.log t) : ℝ) := by
  have unit : ∀ i, ‖G.orthogonalSite i‖ = 1 := by
    rintro ⟨e, b'⟩
    cases b'
    · exact G.orthogonalSite_unit e
    · rw [G.orthogonalSite_antipodal, norm_neg, G.orthogonalSite_unit]
  have balance : ∑ i, G.orthogonalSite i = 0 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, G.orthogonalSite_antipodal,
      neg_add_cancel, Finset.sum_const_zero]
  obtain ⟨z, hz, cost⟩ := placeCut G.orthogonalSite unit balance (portCut G U)
    hb (graphLoad G U b cross) hc
  refine (movePrice p hp hd G.orthogonalSite (portCut G U) z (-z) n t T ht).trans ?_
  rw [WithBot.coe_le_coe, antipodalDist, hz]
  rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at cost
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right cost (Real.log_natCast_nonneg n))).trans
  exact le_of_eq (by ring)

-- The width is measured only on the final sites. It is the same for the
-- ordinary sum and for every power of the output box.
private theorem menuBound (G : OAI.Hierarchy.IncidenceGraph) [DecidableEq (G.E × Bool)]
    (p : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (EuclideanSpace ℝ (Fin (Fintype.card G.E))) ℚ)
    (hp : p.Triv) (hd : p.dist = dist)
    (Z : Finset (EuclideanSpace ℝ (Fin (Fintype.card G.E))))
    (hz : ∀ i, G.orthogonalSite i ∈ Z)
    (C : Finset (Finset G.V)) (b n t : ℕ) [Nonempty (Fin n)]
    (hb : 0 < Real.sqrt b) (cross : ∀ U ∈ C, b ≤ (G.boundaryEdges U).card)
    (border : (OAI.Hierarchy.equalityWireRaw G.E ℚ n).coeff ∈ OAI.LinearAlgebra.SpectralBooks.affineZariskiClosure
      (OAI.Hierarchy.ABPFirstCut.rankSumsOn (fun U : C => portCut G U.val) t))
    (c : ℝ) (hc : 0 ≤ c) :
    2 * c * (Real.sqrt b * Real.log n - Real.log t) ≤
      (Fintype.card G.E : ℝ) * Real.log n * c ^ 2 + p.width Z * Real.log C.card := by
  let B := OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box.legs G.orthogonalSite (fun _ => Fin n)
  have onZ : B.On Z := OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Format.legs_on (x := G.orthogonalSite) hz
  have ne : Nonempty B.I := ⟨fun _ => Classical.ofNonempty⟩
  let cost : ℝ := 2 * (Fintype.card G.E : ℝ) * Real.log n +
    (Fintype.card G.E : ℝ) * Real.log n * c ^ 2 -
    2 * c * (Real.sqrt b * Real.log n - Real.log t)
  have h : 2 * (Fintype.card G.E : ℝ) * Real.log n ≤ cost + p.width Z * Real.log C.card := by
    apply closurePrice p hp onZ border (targetPrice G p hd n)
    intro T hT
    obtain ⟨Y, eq, cap⟩ := OAI.Hierarchy.ABPFirstCut.rankSumsOn_decomposition
      (τ := fun _ => Fin n) (fun U : C => portCut G U.val) hT
    have prices (U : C) : p (B.tensor (Y U)) ≤ ↑cost :=
      cutTerm G p hp hd U.val b n t hb (cross _ U.property) _ (cap U) c hc
    have sum := p.finsum_le onZ Y prices
    rw [finsum_eq_sum_of_fintype, eq, Nat.card_eq_fintype_card, Fintype.card_coe,
      ← WithBot.coe_add] at sum
    exact sum
  unfold cost at h
  linarith

-- Optimize the common displacement. Here d is half the target price,
-- A is the common lower bound on cut loads and w is the menu overhead.
private theorem mixedCut {A R d w : ℝ} (hd : 0 < d)
    (budget : ∀ c : ℝ, 0 ≤ c → 2 * c * (A - R) ≤ d * c ^ 2 + w) :
    A - Real.sqrt (d * w) ≤ R := by
  rw [sub_le_comm]
  by_cases h : A - R ≤ 0
  · exact h.trans (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  have opt := budget ((A - R) / d) (div_nonneg (not_le.mp h).le hd.le)
  field_simp at opt
  linarith

private theorem aboveSlope {e W : ℝ} {J n b k t : ℕ}
    (slope : (k : ℝ) + 1 < Real.sqrt b) (hn : 1 < (n : ℝ))
    (large : e * W * Real.log J < Real.log n)
    (bound : Real.sqrt b * Real.log n -
      Real.sqrt (e * Real.log n * (W * Real.log J)) ≤ Real.log t) :
    n ^ k < t := by
  have pos := Real.log_pos hn
  have loss : Real.sqrt (e * Real.log n * (W * Real.log J)) < Real.log n := by
    apply (Real.sqrt_lt' pos).mpr
    linarith only [mul_lt_mul_of_pos_right large pos]
  have price : Real.log ((n : ℝ) ^ k) < Real.log t := by
    rw [Real.log_pow]
    linarith only [bound, loss, mul_lt_mul_of_pos_right slope pos]
  by_contra! h
  rcases t with _ | t
  · rw [Nat.cast_zero, Real.log_zero, Real.log_pow] at price
    exact (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg _) pos.le)) price
  · exact (not_le_of_gt price) (Real.log_le_log (by positivity) (by exact_mod_cast h))

-- Vanishing equations over the rationals extend across the coefficient
-- field by the two side factorizations in the locked interface.
private theorem rationalBorder {E J : Type} [Fintype E] [DecidableEq (E × Bool)] [Fintype J]
    (F : Type) [Field F] [CharZero F] (cuts : J → Finset (E × Bool)) (n t : ℕ)
    (border : (OAI.Hierarchy.equalityWireRaw E F n).coeff ∈ OAI.LinearAlgebra.SpectralBooks.affineZariskiClosure
      (OAI.Hierarchy.ABPFirstCut.rankSumsOn cuts t)) :
    (OAI.Hierarchy.equalityWireRaw E ℚ n).coeff ∈ OAI.LinearAlgebra.SpectralBooks.affineZariskiClosure
      (OAI.Hierarchy.ABPFirstCut.rankSumsOn cuts t) := by
  intro q hq
  apply (algebraMap ℚ F).injective
  rw [map_zero, MvPolynomial.map_eval]
  have wire : algebraMap ℚ F ∘ (OAI.Hierarchy.equalityWireRaw E ℚ n).coeff =
      (OAI.Hierarchy.equalityWireRaw E F n).coeff := by
    funext x
    simp [Function.comp_def, OAI.Hierarchy.equalityWireRaw, apply_ite]
  rw [wire]
  exact border _ (Frozen.extendEquation F n t cuts q hq)

theorem frozenCore : Frozen.Statement := by
  classical
  intro supply F fieldF charF G nonempty C b k crosses slope
  obtain ⟨p, modular, hd⟩ := supply (Fintype.card G.E)
  let Z := Finset.univ.image G.orthogonalSite
  have hz (i) : G.orthogonalSite i ∈ Z :=
    Finset.mem_image_of_mem G.orthogonalSite (Finset.mem_univ i)
  have hb : 0 < Real.sqrt b := lt_trans (by positivity) slope
  have grows : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, big⟩ := Filter.eventually_atTop.mp
    (grows.eventually (Filter.eventually_gt_atTop
      ((Fintype.card G.E : ℝ) * p.width Z * Real.log C.card)))
  refine ⟨max N 2, ?_⟩
  intro n hn t border
  have hn' : 1 < n := (le_max_right N 2).trans hn
  have hnR : 1 < (n : ℝ) := by exact_mod_cast hn'
  have alphabet : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have edges : 0 < (Fintype.card G.E : ℝ) := by exact_mod_cast Fintype.card_pos
  have rat := rationalBorder F (fun U : C => portCut G U.val) n t border
  apply aboveSlope slope hnR (big n ((le_max_left N 2).trans hn))
  exact mixedCut (mul_pos edges (Real.log_pos hnR))
    (menuBound G p modular.triv hd Z hz C b n t hb crosses rat)
