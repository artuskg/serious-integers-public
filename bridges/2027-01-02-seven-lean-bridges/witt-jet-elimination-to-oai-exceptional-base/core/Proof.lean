import Frozen

-- Transport the slot index and its weight along an equivalence.
private noncomputable def indexEquiv (ι : Type) (s : ℕ) :
    ι × Fin s ≃ WittJet.WittIndex (fun _ : ι => s) where
  toFun a := ⟨a.1, a.2⟩
  invFun a := (a.1, a.2)
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def toJet {ι K : Type} [Field K] {s : ℕ}
    (f : OAI.NumberTheory.ABC.Witt.WP ι s K) : WittJet.JetRing K (fun _ : ι => s) :=
  MvPolynomial.rename (indexEquiv ι s) f

private theorem toJet_ne_zero {ι K : Type} [Field K] {s : ℕ}
    {f : OAI.NumberTheory.ABC.Witt.WP ι s K} (hf : f ≠ 0) : toJet f ≠ 0 :=
  fun h => hf ((MvPolynomial.rename_eq_zero_iff_of_injective f (indexEquiv ι s).injective).mp h)

private theorem weight_index {ι : Type} {s : ℕ}
    (p : ℕ) (a : ι × Fin s →₀ ℕ) :
    (WittJet.monomialWeight p (a.mapDomain (indexEquiv ι s)) : ℝ) =
      Finsupp.weight (OAI.NumberTheory.ABC.Witt.wt p) a := by
  unfold WittJet.monomialWeight
  rw [Finsupp.weight_mapDomain]
  simp [Finsupp.weight_apply, Finsupp.sum, WittJet.coordWeight, indexEquiv, OAI.NumberTheory.ABC.Witt.wt, nsmul_eq_mul]

private theorem support_iff {ι K : Type} [Field K] {s : ℕ}
    (p : ℕ) (f : OAI.NumberTheory.ABC.Witt.WP ι s K) (P : ℝ → Prop) :
    (∀ b ∈ (toJet f).support, P (WittJet.monomialWeight p b)) ↔
      ∀ a ∈ f.support, P (Finsupp.weight (OAI.NumberTheory.ABC.Witt.wt p) a) := by
  classical
  unfold toJet
  rw [MvPolynomial.support_rename_of_injective (indexEquiv ι s).injective]
  constructor
  · intro h a ha
    rw [← weight_index]
    exact h _ (Finset.mem_image_of_mem _ ha)
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [weight_index]
    exact h a ha

private theorem degree_iff {ι K : Type} [Field K] {s : ℕ}
    (p d : ℕ) (f : OAI.NumberTheory.ABC.Witt.WP ι s K) :
    toJet f ∈ WittJet.totalWeightLE p K _ d ↔ OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.wt p) (d : ℝ) f := by
  rw [← WittJet.mem_ball_weightValuation_natCast, WittJet.mem_ball_weightValuation]
  exact support_iff p f (fun y => y ≤ (d : ℝ))

private theorem deg_map_iff {K L : Type} [Field K] [Field L] {ι : Type} {s : ℕ}
    (φ : K →+* L) (p : ℕ) (d : ℝ) (f : OAI.NumberTheory.ABC.Witt.WP ι s K) :
    OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.wt p) d (MvPolynomial.map φ f) ↔
      OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.wt p) d f := by
  unfold OAI.NumberTheory.ABC.Witt.Deg OAI.NumberTheory.ABC.Witt.OnSupp
  rw [MvPolynomial.support_map_of_injective f φ.injective]

private theorem low_map_iff {K L : Type} [Field K] [Field L] {ι : Type} {s : ℕ}
    (φ : K →+* L) (p : ℕ) (d : ℝ) (f : OAI.NumberTheory.ABC.Witt.WP ι s K) :
    OAI.NumberTheory.ABC.Witt.Low (OAI.NumberTheory.ABC.Witt.wt p) d (MvPolynomial.map φ f) ↔
      OAI.NumberTheory.ABC.Witt.Low (OAI.NumberTheory.ABC.Witt.wt p) d f := by
  unfold OAI.NumberTheory.ABC.Witt.Low OAI.NumberTheory.ABC.Witt.OnSupp
  rw [MvPolynomial.support_map_of_injective f φ.injective]

-- Comparison on constants and slots makes translation commute with field extension.
private theorem base_change_shift {K L : Type} [Field K] [Field L] {ι : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]
    (φ : K →+* L) (z : ι → OAI.NumberTheory.ABC.Witt.W p s K) (f : OAI.NumberTheory.ABC.Witt.WP ι s K) :
    MvPolynomial.map φ (OAI.NumberTheory.ABC.Witt.shift z f) =
      OAI.NumberTheory.ABC.Witt.shift (fun i => OAI.NumberTheory.ABC.Witt.W.map φ (z i)) (MvPolynomial.map φ f) := by
  have eq : (MvPolynomial.map φ).comp (OAI.NumberTheory.ABC.Witt.shift z).toRingHom =
      (OAI.NumberTheory.ABC.Witt.shift (fun i => OAI.NumberTheory.ABC.Witt.W.map φ (z i))).toRingHom.comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    · rintro ⟨i,j⟩
      change MvPolynomial.map φ (OAI.NumberTheory.ABC.Witt.shift z (MvPolynomial.X (i,j))) =
        OAI.NumberTheory.ABC.Witt.shift (fun i => OAI.NumberTheory.ABC.Witt.W.map φ (z i)) (MvPolynomial.map φ (MvPolynomial.X (i,j)))
      have hc : OAI.NumberTheory.ABC.Witt.W.map (MvPolynomial.map φ)
          (OAI.NumberTheory.ABC.Witt.W.map MvPolynomial.C (z i) :
            OAI.NumberTheory.ABC.Witt.W p s (OAI.NumberTheory.ABC.Witt.WP ι s K)) =
          OAI.NumberTheory.ABC.Witt.W.map MvPolynomial.C (OAI.NumberTheory.ABC.Witt.W.map φ (z i)) := by
        apply OAI.NumberTheory.ABC.Witt.W.ext
        intro n
        simp only [OAI.NumberTheory.ABC.Witt.W.slot_map, MvPolynomial.map_C]
      have hx : OAI.NumberTheory.ABC.Witt.W.map (MvPolynomial.map φ)
          (OAI.NumberTheory.ABC.Witt.wx i :
            OAI.NumberTheory.ABC.Witt.W p s (OAI.NumberTheory.ABC.Witt.WP ι s K)) = OAI.NumberTheory.ABC.Witt.wx i := by
        apply OAI.NumberTheory.ABC.Witt.W.ext
        intro n
        exact MvPolynomial.map_X φ (i,n)
      rw [MvPolynomial.map_X, OAI.NumberTheory.ABC.Witt.shift, OAI.NumberTheory.ABC.Witt.shift,
        OAI.NumberTheory.ABC.Witt.waeval, OAI.NumberTheory.ABC.Witt.waeval, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X,
        ← OAI.NumberTheory.ABC.Witt.W.slot_map (MvPolynomial.map φ), map_add, hc, hx]
  exact DFunLike.congr_fun eq f

private theorem low_shift_map_iff {K L : Type} [Field K] [Field L] {ι : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]
    (φ : K →+* L) (z : ι → OAI.NumberTheory.ABC.Witt.W p s K) (d : ℝ) (f : OAI.NumberTheory.ABC.Witt.WP ι s K) :
    OAI.NumberTheory.ABC.Witt.Low (OAI.NumberTheory.ABC.Witt.wt p) d
        (OAI.NumberTheory.ABC.Witt.shift (fun i => OAI.NumberTheory.ABC.Witt.W.map φ (z i)) (MvPolynomial.map φ f)) ↔
      OAI.NumberTheory.ABC.Witt.Low (OAI.NumberTheory.ABC.Witt.wt p) d (OAI.NumberTheory.ABC.Witt.shift z f) := by
  rw [← base_change_shift, low_map_iff]

private theorem slot_wx {ι K : Type} [Field K] {s p : ℕ}
    (i : ι) (j : Fin s) :
    (OAI.NumberTheory.ABC.Witt.wx i : OAI.NumberTheory.ABC.Witt.W p s (OAI.NumberTheory.ABC.Witt.WP ι s K)).slot j =
      MvPolynomial.X (i,j) := rfl

private theorem shifted_variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (s : ℕ) (x : ι → WittVector p K) (i : ι) :
    OAI.NumberTheory.ABC.Witt.W.map (algebraMap K (WittJet.JetRing K (fun _ : ι => s))) (OAI.NumberTheory.ABC.Witt.W.ofFull (s := s) (x i)) +
      OAI.NumberTheory.ABC.Witt.W.map (MvPolynomial.rename (indexEquiv ι s)) (OAI.NumberTheory.ABC.Witt.wx (p := p) i) =
    OAI.NumberTheory.ABC.Witt.W.ofFull (WittVector.map MvPolynomial.C (x i) + WittJet.genericWittPoint p K (fun _ : ι => s) i) := by
  rw [map_add]
  apply congrArg₂ (· + ·)
  · apply OAI.NumberTheory.ABC.Witt.W.ext
    intro j
    rw [OAI.NumberTheory.ABC.Witt.W.slot_map, OAI.NumberTheory.ABC.Witt.W.slot_ofFull,
      OAI.NumberTheory.ABC.Witt.W.slot_ofFull, WittVector.map_coeff]; rfl
  · apply OAI.NumberTheory.ABC.Witt.W.ext
    intro j
    rw [OAI.NumberTheory.ABC.Witt.W.slot_map, slot_wx, MvPolynomial.rename_X, OAI.NumberTheory.ABC.Witt.W.slot_ofFull]
    exact (WittJet.coeff_genericWittPoint (p := p) (K := K) (dep := fun _ : ι => s) ⟨i, j⟩).symm

-- After renaming, truncated translation is translation by any full lift.
private theorem shift_translate {ι K : Type} [Field K] {s : ℕ} {p : ℕ} [Fact p.Prime]
    (x : ι → WittVector p K) (f : OAI.NumberTheory.ABC.Witt.WP ι s K) :
    toJet (OAI.NumberTheory.ABC.Witt.shift (fun i => OAI.NumberTheory.ABC.Witt.W.ofFull (x i)) f) =
      WittJet.translate (fun _ : ι => s) x (toJet f) := by
  unfold toJet
  rw [OAI.NumberTheory.ABC.Witt.shift, OAI.NumberTheory.ABC.Witt.waeval, MvPolynomial.comp_aeval_apply,
    WittJet.translate_eq_eval, WittJet.eval, MvPolynomial.aeval_rename]
  refine congrArg (fun u : ι × Fin s → WittJet.JetRing K (fun _ : ι => s) => MvPolynomial.aeval u f) ?_
  funext a
  have hc : OAI.NumberTheory.ABC.Witt.W.map (MvPolynomial.rename (indexEquiv ι s))
      (OAI.NumberTheory.ABC.Witt.W.map MvPolynomial.C (OAI.NumberTheory.ABC.Witt.W.ofFull (x a.1)) :
        OAI.NumberTheory.ABC.Witt.W p s (OAI.NumberTheory.ABC.Witt.WP ι s K)) =
      OAI.NumberTheory.ABC.Witt.W.map (algebraMap K (WittJet.JetRing K (fun _ : ι => s)))
        (OAI.NumberTheory.ABC.Witt.W.ofFull (s := s) (x a.1)) := by
    apply OAI.NumberTheory.ABC.Witt.W.ext
    intro j
    simp only [OAI.NumberTheory.ABC.Witt.W.slot_map, MvPolynomial.rename_C, MvPolynomial.algebraMap_eq]
  rw [← OAI.NumberTheory.ABC.Witt.W.slot_map (MvPolynomial.rename (R := K) (indexEquiv ι s)), map_add, hc,
    shifted_variable, OAI.NumberTheory.ABC.Witt.W.slot_ofFull]
  rfl

private theorem low_translate_iff {ι K : Type} [Field K] {s : ℕ} {p : ℕ} [Fact p.Prime]
    (x : ι → WittVector p K) (d : ℝ) (f : OAI.NumberTheory.ABC.Witt.WP ι s K) :
    (∀ b ∈ (WittJet.translate (fun _ : ι => s) x (toJet f)).support,
      d ≤ (WittJet.monomialWeight p b : ℝ)) ↔
      OAI.NumberTheory.ABC.Witt.Low (OAI.NumberTheory.ABC.Witt.wt p) d
        (OAI.NumberTheory.ABC.Witt.shift (fun i => OAI.NumberTheory.ABC.Witt.W.ofFull (x i)) f) := by
  rw [← shift_translate]
  exact support_iff p _ (fun y => d ≤ y)

-- A negative radius exponent in the trivial valuation forces vanishing.
private theorem ball_nonneg {K : Type} [Field K] [DecidablePred fun a : K => a = 0]
    {c : ℝ} (hc : 0 ≤ c) (y : K) :
    y ∈ (1 : Valuation K NNReal).ball K c :=
  Valuation.mem_ball_one.mpr fun _ => hc

private theorem ball_negative {K : Type} [Field K] [DecidablePred fun a : K => a = 0]
    {c : ℝ} (hc : c < 0) (y : K) :
    y ∈ (1 : Valuation K NNReal).ball K c ↔ y = 0 := by
  rw [Valuation.mem_ball_one]
  exact ⟨fun h => Classical.byContradiction fun hy => hc.not_ge (h hy), fun h hy => (hy h).elim⟩

private theorem witt_size_zero {K : Type} [Field K] [DecidablePred fun a : K => a = 0] {p : ℕ} [Fact p.Prime]
    (s : ℕ) (x : WittVector p K) :
    (1 : Valuation K NNReal).WittSizeLE K s 0 x :=
  fun _ _ => ball_nonneg (by simp) _

private theorem order_iff {ι K : Type} [Field K] [DecidablePred fun a : K => a = 0] {s : ℕ} {p : ℕ} [Fact p.Prime]
    (x : ι → WittVector p K) (d : ℝ) {c : ℝ} (hc : c < 0) (f : OAI.NumberTheory.ABC.Witt.WP ι s K) :
    (1 : Valuation K NNReal).HasOrderAt x d c (toJet f) ↔
      OAI.NumberTheory.ABC.Witt.Low (OAI.NumberTheory.ABC.Witt.wt p) d
        (OAI.NumberTheory.ABC.Witt.shift (fun i => OAI.NumberTheory.ABC.Witt.W.ofFull (x i)) f) := by
  rw [← low_translate_iff]
  constructor
  · intro h b hb
    exact le_of_not_gt fun lt => MvPolynomial.mem_support_iff.mp hb ((ball_negative hc _).mp (h b lt))
  · intro h b lt
    exact (ball_negative hc _).mpr (MvPolynomial.notMem_support_iff.mp fun hb => lt.not_ge (h b hb))

private theorem no_bad_of_zero {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {s : ℕ} (f : OAI.NumberTheory.ABC.Witt.WP ι s K) (hf : f ≠ 0)
    (hd : OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.wt p) 0 f)
    (z : ι → OAI.NumberTheory.ABC.Witt.W p s K) {d : ℝ} (hd₀ : 0 < d) :
    ¬ OAI.NumberTheory.ABC.Witt.Low (OAI.NumberTheory.ABC.Witt.wt p) d (OAI.NumberTheory.ABC.Witt.shift z f) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have eq : f = MvPolynomial.C (f.coeff 0) :=
    MvPolynomial.eq_C_of_mem_weightLE_zero (w := OAI.NumberTheory.ABC.Witt.wt p) (f := f) (fun i => pow_pos hp i.2.val)
      (MvPolynomial.mem_weightLE.mpr hd)
  have hn : f.coeff 0 ≠ 0 := fun h => hf (eq.trans (by rw [h, map_zero]))
  have fixed : OAI.NumberTheory.ABC.Witt.shift z f = f := by
    calc
      OAI.NumberTheory.ABC.Witt.shift z f = OAI.NumberTheory.ABC.Witt.shift z (MvPolynomial.C (f.coeff 0)) :=
        congrArg (OAI.NumberTheory.ABC.Witt.shift z) eq
      _ = MvPolynomial.C (f.coeff 0) := by rw [MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
      _ = f := eq.symm
  rw [fixed]
  intro low
  exact hd₀.not_ge (by simpa only [map_zero] using low 0 (MvPolynomial.mem_support_iff.mpr hn))

private noncomputable def twist {K L : Type} [Field K] [Field L]
    (φ : K →+* L) (p m : ℕ) [Fact p.Prime] [CharP L p] : K →+* L :=
  (iterateFrobenius L p m).comp φ

private theorem twist_injective {K L : Type} [Field K] [Field L]
    (φ : K →+* L) (p m : ℕ) [Fact p.Prime] [CharP L p] :
    Function.Injective (twist φ p m) :=
  (iterateFrobenius_inj L p m).comp φ.injective

-- Apply the supplied eliminator at size zero and loss one. The first coordinate
-- is raised to a Frobenius power, which remains injective.
private theorem twisted_cover {K L : Type} [Field K] [Field L] {p : ℕ} [Fact p.Prime] {m A θ : ℕ}
    (elim : Frozen.UnitElimination) [CharP L p] [PerfectField L] [Infinite L]
    (φ : K →+* L) (hA : 0 < A) (hθ : 0 < θ)
    (hp : WittJet.eliminationDegree 1 m A < p)
    (f : OAI.NumberTheory.ABC.Witt.WP Unit (m + 1) K) (hf : f ≠ 0)
    (hd : OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.wt p) (↑(A * θ) : ℝ) f) :
    ∃ h : MvPolynomial Unit L, h ≠ 0 ∧
      h.totalDegree ≤ WittJet.eliminationDegree 1 m A ∧
      ∀ z : Unit → OAI.NumberTheory.ABC.Witt.W p (m + 1) K,
        OAI.NumberTheory.ABC.Witt.Low (OAI.NumberTheory.ABC.Witt.wt p) (θ : ℝ)
          (OAI.NumberTheory.ABC.Witt.shift z f) →
        MvPolynomial.eval (fun i => twist φ p m ((z i).slot 0)) h = 0 := by
  classical
  let g := MvPolynomial.map φ f
  have hg : g ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective φ φ.injective)).mpr hf
  have deg : toJet g ∈ WittJet.totalWeightLE p L _ (A * θ) :=
    (degree_iff p (A * θ) g).mpr ((deg_map_iff φ p _ f).mpr hd)
  obtain ⟨h, hn, dh, small⟩ :=
    elim (m := m) hA hθ (toJet_ne_zero hg) hp deg
  refine ⟨h, hn, dh, ?_⟩
  intro z hz
  choose x hx using fun i => OAI.NumberTheory.ABC.Witt.W.ofFull_surjective (OAI.NumberTheory.ABC.Witt.W.map φ (z i))
  have base (i : Unit) : (x i).coeff 0 = φ ((z i).slot 0) :=
    congrArg (fun y : OAI.NumberTheory.ABC.Witt.W p (m + 1) L => y.slot 0) (hx i)
  have negθ : -(θ : ℝ) < 0 := neg_neg_of_pos (by exact_mod_cast hθ)
  have ord : (1 : Valuation L NNReal).HasOrderAt x (θ : ℝ) (-(θ : ℝ)) (toJet g) := by
    apply (order_iff x (θ : ℝ) negθ g).mpr
    rw [funext hx]
    exact (low_shift_map_iff φ z _ f).mpr hz
  have val : MvPolynomial.eval (fun i => WittJet.firstCoordPow (m + 1) (x i)) h ∈
      (1 : Valuation L NNReal).ball L (-(p : ℝ) ^ m) := by
    simpa using small L (1 : Valuation L NNReal) (x := x) (σ := 0) (ρ := 1)
      le_rfl zero_le_one (fun i => witt_size_zero _ (x i)) (by simpa using ord)
  have negp : -(p : ℝ) ^ m < 0 := neg_neg_of_pos
    (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m)
  have root := (ball_negative negp _).mp val
  simpa only [WittJet.firstCoordPow_apply, Nat.add_sub_cancel, base, twist,
    RingHom.comp_apply, iterateFrobenius_def] using root

private theorem frobenius_roots {K L : Type} [Field K] [Field L]
    (φ : K →+* L) (p m : ℕ) [Fact p.Prime] [CharP L p]
    (h : MvPolynomial Unit L) (hn : h ≠ 0) :
    ∃ T : Finset K, T.card ≤ h.totalDegree ∧
      ∀ a : K, MvPolynomial.eval (fun _ => twist φ p m a) h = 0 → a ∈ T := by
  classical
  let g := MvPolynomial.uniqueAlgEquiv L Unit h
  have hne : g ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.uniqueAlgEquiv L Unit).injective).mpr hn
  have deg : g.natDegree ≤ h.totalDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hi
    unfold g
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    change h.totalDegree < (Finsupp.single (default : Unit) n).degree
    rwa [Finsupp.degree_single]
  let T := g.roots.toFinset
  let e := twist φ p m
  have he : Function.Injective e := twist_injective φ p m
  refine ⟨T.preimage e he.injOn, ?_, ?_⟩
  · have le : (T.preimage e he.injOn).card ≤ T.card :=
      Finset.card_le_card_of_injOn e (fun _ ha => Finset.mem_preimage.mp ha) he.injOn
    exact le.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' g).trans deg))
  · intro a ha
    rw [Finset.mem_preimage]
    unfold T
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact (MvPolynomial.eval₂_uniqueAlgEquiv (φ := RingHom.id L) (a := fun _ : Unit => e a) (f := h)).trans ha

private theorem width (s : ℕ) : s + 1 ≤ 2 ^ s := by
  induction s with
  | zero => decide
  | succ s ih => rw [pow_succ]; omega

private theorem exponent (s : ℕ) : 2 + (s + 1) * (s + 1) ≤ 3 * 2 ^ s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ]
    nlinarith [Nat.zero_le (s * s)]

private theorem comparison_strict (s A : ℕ) (ha : 0 < A) :
    3 * (s * A + 2) ^ (s + 1) < (8 * A) ^ (2 ^ s) := by
  have b : s * A + 2 ≤ 2 ^ (s + 1) * A := calc
    s * A + 2 ≤ (s + 2) * A := by nlinarith
    _ ≤ 2 ^ (s + 1) * A := Nat.mul_le_mul_right A (width (s + 1))
  calc
    3 * (s * A + 2) ^ (s + 1)
        < 2 ^ 2 * (s * A + 2) ^ (s + 1) :=
          Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ ≤ 2 ^ 2 * (2 ^ (s + 1) * A) ^ (s + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)
    _ = 2 ^ (2 + (s + 1) * (s + 1)) * A ^ (s + 1) := by
          rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    _ ≤ 2 ^ (3 * 2 ^ s) * A ^ (2 ^ s) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (exponent s))
            (Nat.pow_le_pow_right ha (width s))
    _ = (8 * A) ^ (2 ^ s) := by rw [pow_mul, mul_pow]; rfl

-- Pass to the algebraic closure, then pull the finite root set back to K.
private theorem direct_cover (elim : Frozen.UnitElimination)
    (s : ℕ) [NeZero s] (A : ℕ) (hA : 0 < A) (p : ℕ) [Fact p.Prime]
    (hp : 3 * (s * A + 2) ^ (s + 1) < p) {K : Type} [Field K] [CharP K p]
    (f : OAI.NumberTheory.ABC.Witt.WP Unit s K) (hf : f ≠ 0)
    (hd : OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.wt p) (A * (p : ℝ) ^ (s - 1)) f) :
    ∃ S : Finset K, S.card ≤ 3 * (s * A + 2) ^ (s + 1) ∧
      ∀ z : Unit → OAI.NumberTheory.ABC.Witt.W p s K,
        OAI.NumberTheory.ABC.Witt.Low (OAI.NumberTheory.ABC.Witt.wt p) ((p : ℝ) ^ (s - 1))
          (OAI.NumberTheory.ABC.Witt.shift z f) → (z ()).slot 0 ∈ S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne s)
  let φ := algebraMap K (AlgebraicClosure K)
  have guard : WittJet.eliminationDegree 1 m A < p := by
    simpa [WittJet.eliminationDegree] using hp
  obtain ⟨h, hn, dg, van⟩ := twisted_cover elim φ hA (pow_pos (Fact.out : p.Prime).pos m)
    guard f hf (by simpa using hd)
  obtain ⟨S, card, roots⟩ := frobenius_roots φ p m h hn
  refine ⟨S, card.trans (by simpa [WittJet.eliminationDegree] using dg), ?_⟩
  intro z hz
  have baseEq : (fun i : Unit => twist φ p m ((z i).slot 0)) =
      (fun _ : Unit => twist φ p m ((z ()).slot 0)) := by
    funext i
    cases i
    rfl
  have hroot := van z (by simpa using hz)
  rw [baseEq] at hroot
  exact roots _ hroot

-- Keep the last eliminant with multiplicity. The prime guard is needed only
-- for the preceding descent, before the last determinant.
private theorem last_step {ι L : Type} [Fintype ι] [Field L] {p : ℕ} [Fact p.Prime]
    [CharP L p] [PerfectField L] [Infinite L] {dep : ι → ℕ} {Q : WittJet.JetRing L dep}
    {N t γ : ℕ} {S : Set (WittJet.WittIndex dep)}
    (degree : Q ∈ WittJet.totalWeightLE p L dep γ) (hN : 0 < N) (hγ : 0 < γ) (hQ : Q ≠ 0)
    (hp : (N + 2) ^ (t + 1) < p) (lower : IsLowerSet S)
    (first : WittJet.firstCoords dep ⊆ S) (ht : Sᶜ.ncard = t) :
    ∃ w : ℕ, 0 < w ∧ ∃ R ∈ MvPolynomial.supported L S,
      R ≠ 0 ∧ R ∈ WittJet.smallWherever p Q γ ((t + 1) * (γ / N)) (w, w / (N + 2) ^ (t + 2)) := by
  classical
  cases t with
  | zero =>
    obtain rfl : S = .univ := by simpa using (Set.ncard_eq_zero (Set.toFinite _)).mp ht
    simpa using WittJet.exists_eliminant hN hγ lower hQ (by simp)
      (Ideal.subset_span (WittJet.self_mem_smallWherever degree))
  | succ t =>
    obtain ⟨y, hy⟩ := Sᶜ.toFinite.exists_minimal (Set.nonempty_of_ncard_ne_zero (by omega))
    have lower' : IsLowerSet (insert y S) := by
      rintro a b le (rfl | ha)
      · exact or_iff_not_imp_right.mpr fun hb => hy.eq_of_le hb le
      · exact .inr (lower le ha)
    have card : (insert y S)ᶜ.ncard = t := by
      rw [Set.insert_eq, Set.compl_union, ← Set.sdiff_eq_compl_inter,
        Set.ncard_sdiff_singleton_of_mem hy.prop, ht, t.add_sub_cancel]
    have guard : (N + 2) ^ (t + 2) < p := hp
    obtain ⟨w, pos, R, mem, ne, small⟩ := WittJet.exists_mem_supported_smallWherever degree hN hγ hQ
      guard lower' (first.trans (Set.subset_insert ..)) card
    have light : (w : ℝ) < p * (w / (N + 2) ^ (t + 2)) := by
      rw [← mul_div_assoc, lt_div_iff₀' (by positivity), mul_lt_mul_iff_left₀ (by positivity)]
      exact_mod_cast guard
    obtain ⟨G, memG, neG, span⟩ := WittJet.exists_mem_span_smallWherever (ε := (γ : ℝ) / N)
      degree first lower' ne mem small light
    rw [Nat.cast_succ, add_one_mul, ← ht]
    exact WittJet.exists_eliminant hN hγ lower neG memG span

private theorem translate_first {L : Type} [Field L] {p : ℕ} [Fact p.Prime]
    (x : Unit → WittVector p L) (g : MvPolynomial Unit L) (m : ℕ) :
    WittJet.translate (fun _ : Unit => m + 1) x (WittJet.renameFirst m g) =
      WittJet.renameFirst m (MvPolynomial.aeval (fun _ : Unit => MvPolynomial.C ((x ()).coeff 0) + MvPolynomial.X ()) g) := by
  unfold WittJet.renameFirst
  rw [WittJet.translate_eq_eval, WittJet.eval, MvPolynomial.aeval_rename, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun u : Unit → WittJet.JetRing L (fun _ : Unit => m + 1) => MvPolynomial.aeval u g) ?_
  funext i
  cases i
  simp [WittJet.genericWittPoint, WittVector.add_coeff_zero]

private theorem equiv_at_add {L : Type} [Field L]
    (a : L) (g : MvPolynomial Unit L) :
    (MvPolynomial.uniqueAlgEquiv L Unit g).comp (Polynomial.X + Polynomial.C a) =
      MvPolynomial.uniqueAlgEquiv L Unit (MvPolynomial.aeval (fun _ : Unit => MvPolynomial.C a + MvPolynomial.X ()) g) := by
  let E := (MvPolynomial.uniqueAlgEquiv L Unit).toAlgHom
  have key : E (MvPolynomial.C a + MvPolynomial.X ()) = Polynomial.X + Polynomial.C a := by
    change MvPolynomial.eval₂ Polynomial.C (fun _ : Unit => Polynomial.X) (MvPolynomial.C a + MvPolynomial.X ()) = _
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, add_comm]
  change _ = E (MvPolynomial.aeval (fun _ : Unit => MvPolynomial.C a + MvPolynomial.X ()) g)
  rw [MvPolynomial.comp_aeval_apply, key]
  exact MvPolynomial.eval₂_const_uniqueAlgEquiv (φ := Polynomial.C) (a := Polynomial.X + Polynomial.C a) (f := g)

-- On the first slot, the weight of a monomial equals its ordinary degree.
private theorem first_multiplicity {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {m : ℕ}
    [DecidablePred fun a : L => a = 0]
    (x : Unit → WittVector p L) (g : MvPolynomial Unit L) (hg : MvPolynomial.uniqueAlgEquiv L Unit g ≠ 0)
    {η : ℝ} (disc : WittJet.renameFirst m g ∈
      ((1 : Valuation L NNReal).wittDiscNorm x 1).ball L (-η)) :
    ⌈η⌉₊ ≤ Polynomial.rootMultiplicity ((x ()).coeff 0) (MvPolynomial.uniqueAlgEquiv L Unit g) := by
  rw [Polynomial.le_rootMultiplicity_iff hg, Polynomial.X_sub_C_pow_dvd_iff,
    equiv_at_add, Polynomial.X_pow_dvd_iff]
  intro n hn
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  let a : Unit →₀ ℕ := Finsupp.single default n
  let e : Unit → WittJet.WittIndex (fun _ : Unit => m + 1) := fun i => ⟨i, 0⟩
  have light : (WittJet.monomialWeight p (a.mapDomain e) : ℝ) < η := by
    simpa only [e, a, WittJet.monomialWeight_first, Finsupp.degree_single] using
      (show ((Finsupp.single (default : Unit) n).degree : ℝ) < η by
        rw [Finsupp.degree_single]; exact Nat.lt_ceil.mp hn)
  have hz := WittJet.mem_ball_wittDiscNorm_one.mp disc (a.mapDomain e) light
  rw [← WittJet.coeff_translate, translate_first] at hz
  exact (MvPolynomial.coeff_rename_mapDomain e WittJet.first_injective _ a).symm.trans hz

-- Every selected root consumes at least the ceiling of w / D in the root multiset.
private theorem thick_roots {L : Type} [Field L]
    (P : Polynomial L) {w D : ℕ} (hw : 0 < w) (hD : 0 < D)
    (le : P.natDegree ≤ w) :
    ∃ T : Finset L, T.card ≤ D ∧
      ∀ a : L, ⌈(w : ℝ) / D⌉₊ ≤ Polynomial.rootMultiplicity a P → a ∈ T := by
  classical
  let r := ⌈(w : ℝ) / D⌉₊
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have wr : w ≤ D * r := by
    have h : (w : ℝ) ≤ D * (r : ℝ) := (div_le_iff₀' (by positivity : 0 < (D : ℝ))).mp
      (Nat.le_ceil ((w : ℝ) / D))
    exact_mod_cast h
  let T := P.roots.toFinset.filter (fun a => r ≤ P.roots.count a)
  refine ⟨T, Nat.le_of_mul_le_mul_right ?_ hr, ?_⟩
  · calc
      T.card * r = ∑ _a ∈ T, r := by simp
      _ ≤ ∑ a ∈ T, P.roots.count a := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
      _ ≤ ∑ a ∈ P.roots.toFinset, P.roots.count a :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = P.roots.card := Multiset.toFinset_sum_count_eq _
      _ ≤ D * r := (Polynomial.card_roots' P).trans (le.trans wr)
  · intro a ha
    have count : r ≤ P.roots.count a := by rw [Polynomial.count_roots]; exact ha
    exact Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hr.trans_le count)), count⟩

-- Use the full vanishing order of the descended polynomial on the first slot.
private theorem divisor_cover {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {m A θ : ℕ}
    [CharP L p] [PerfectField L] [Infinite L]
    (hA : 0 < A) (hθ : 0 < θ) (hp : ((m + 1) * A + 2) ^ (m + 1) < p)
    (f : OAI.NumberTheory.ABC.Witt.WP Unit (m + 1) L) (hf : f ≠ 0)
    (hd : OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.wt p) (↑(A * θ) : ℝ) f) :
    ∃ T : Finset L, T.card ≤ ((m + 1) * A + 2) ^ (m + 2) ∧
      ∀ z : Unit → OAI.NumberTheory.ABC.Witt.W p (m + 1) L,
        OAI.NumberTheory.ABC.Witt.Low (OAI.NumberTheory.ABC.Witt.wt p) (θ : ℝ)
          (OAI.NumberTheory.ABC.Witt.shift z f) → (z ()).slot 0 ∈ T := by
  classical
  let N := (m + 1) * A
  let D := (N + 2) ^ (m + 2)
  have card : (WittJet.firstCoords fun _ : Unit => m + 1)ᶜ.ncard = m := by
    rw [WittJet.firstCoords_eq, Set.ncard_compl, Set.ncard_range_of_injective WittJet.first_injective]
    simp
  have order : ((m : ℝ) + 1) * ((A * θ : ℕ) / N : ℝ) = θ := by
    push_cast [N]
    field_simp
  obtain ⟨w, hw, R, supp, ne, sm⟩ := last_step ((degree_iff p (A * θ) f).mpr hd)
    (N := N) (by unfold N; positivity) (by positivity) (toJet_ne_zero hf) hp
    WittJet.isLowerSet_firstCoords le_rfl card
  rw [WittJet.firstCoords_eq, MvPolynomial.mem_supported] at supp
  obtain ⟨g, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range R _ WittJet.first_injective supp
  rw [order] at sm
  have small : WittJet.renameFirst m g ∈ WittJet.smallWherever p (toJet f) (A * θ : ℕ) θ (w, (w : ℝ) / D) := by
    simpa only [D, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using sm
  have dg : g.totalDegree ≤ w :=
    WittJet.totalDegree_le_of_renameFirst_mem (WittJet.mem_ball_weightValuation_natCast.mp small.1)
  have hg : g ≠ 0 := ne_zero_of_map ne
  let P := MvPolynomial.uniqueAlgEquiv L Unit g
  have nz : P ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.uniqueAlgEquiv L Unit).injective).mpr hg
  have pd : P.natDegree ≤ w := by
    refine le_trans ?_ dg
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    unfold P
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    change g.totalDegree < (Finsupp.single (default : Unit) i).degree
    rwa [Finsupp.degree_single]
  obtain ⟨T, bd, mem⟩ := thick_roots P hw (D := D) (by unfold D; positivity) pd
  refine ⟨T, bd, ?_⟩
  intro z hz
  choose x hx using fun i => OAI.NumberTheory.ABC.Witt.W.ofFull_surjective (z i)
  have inp : toJet f ∈ ((1 : Valuation L NNReal).wittDiscNorm x 1).ball L (-(θ : ℝ)) := by
    apply WittJet.mem_ball_wittDiscNorm_one.mpr
    intro I low
    rw [← WittJet.coeff_translate]
    have above := (low_translate_iff x (θ : ℝ) f).mpr (by rw [funext hx]; exact hz)
    exact MvPolynomial.notMem_support_iff.mp fun hI => low.not_ge (above I hI)
  have out : WittJet.renameFirst m g ∈
      ((1 : Valuation L NNReal).wittDiscNorm x 1).ball L (-((w : ℝ) / D)) := by
    simpa using! small.2 (v := 1) (x := x) (σ := 0) (ρ := 1)
      (fun i => witt_size_zero _ (x i)) (by simpa using! inp)
  have base : (x ()).coeff 0 = (z ()).slot 0 :=
    congrArg (fun y : OAI.NumberTheory.ABC.Witt.W p (m + 1) L => y.slot 0) (hx ())
  rw [← base]
  exact mem _ (first_multiplicity x g nz out)

private theorem badBound_divisor {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {m A θ : ℕ}
    [CharP K p] (hA : 0 < A) (hθ : 0 < θ)
    (hp : ((m + 1) * A + 2) ^ (m + 1) < p)
    (f : OAI.NumberTheory.ABC.Witt.WP Unit (m + 1) K) (hf : f ≠ 0)
    (hd : OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.wt p) (↑(A * θ) : ℝ) f) :
    ∃ S : Finset K, S.card ≤ ((m + 1) * A + 2) ^ (m + 2) ∧
      ∀ z : Unit → OAI.NumberTheory.ABC.Witt.W p (m + 1) K,
        OAI.NumberTheory.ABC.Witt.Low (OAI.NumberTheory.ABC.Witt.wt p) (θ : ℝ)
          (OAI.NumberTheory.ABC.Witt.shift z f) → (z ()).slot 0 ∈ S := by
  classical
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨T, card, vanish⟩ := divisor_cover hA hθ hp (MvPolynomial.map φ f)
    ((map_ne_zero_iff _ (MvPolynomial.map_injective φ φ.injective)).mpr hf)
    ((deg_map_iff φ p _ f).mpr hd)
  refine ⟨T.preimage φ φ.injective.injOn, le_trans ?_ card, ?_⟩
  · exact Finset.card_le_card_of_injOn φ (fun _ h => Finset.mem_preimage.mp h) φ.injective.injOn
  · intro z hz
    exact Finset.mem_preimage.mpr
      (vanish (fun i => OAI.NumberTheory.ABC.Witt.W.map φ (z i)) ((low_shift_map_iff φ z _ f).mpr hz))

theorem frozenCore : Frozen.Statement := by
  refine ⟨fun elim => ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro s _ p _ K _ _ f hf hd z
      exact no_bad_of_zero f hf hd z (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
    · intro s _ A hA
      exact ⟨comparison_strict s A hA, fun p _ hp _ _ _ f hf hd =>
        direct_cover elim s A hA p hp f hf hd⟩
  · intro s _ A θ p _ hA hθ hp K _ _ f hf hd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne s)
    exact badBound_divisor hA hθ hp f hf hd
