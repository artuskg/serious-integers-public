import Frozen

-- The finite correction is a unit on the whole open right half-plane.
private def rightUnit (f : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ f s ∧ f s ≠ 0

open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Motives
open ArtinLSeries NumberField IsDedekindDomain Filter Topology
open ArtinLSeries.GalIsDedekindDomainTheory
open ArtinLSeries.GalIsDedekindDomainTheory.PadicAlgClCondition_2

private theorem changeFactors {ι : Type} {P Q : ℂ → ι → ℂ} {r : ℕ}
    (hP : Frozen.RightProduct P r)
    (uP : ∀ i, rightUnit (fun s => P s i)) (uQ : ∀ i, rightUnit (fun s => Q s i))
    (agree : ∀ᶠ i in cofinite, ∀ s, P s i = Q s i) : Frozen.RightProduct Q r := by
  classical
  obtain ⟨F, hF, hz, hp⟩ := hP
  have hbad : {i | ¬∀ s, P s i = Q s i}.Finite := agree
  let S := hbad.toFinset
  let C := fun (i : ι) (s : ℂ) => Q s i / P s i
  have hc (i : ι) : rightUnit (C i) := by
    intro s hs
    obtain ⟨d, n⟩ := uP i s hs
    obtain ⟨e, m⟩ := uQ i s hs
    exact ⟨e.div d n, div_ne_zero m n⟩
  refine ⟨fun s => F s * ∏ i ∈ S, C i s, hF.mul ?_, ?_, ?_⟩
  · apply DifferentiableOn.fun_finsetProd
    exact fun i _ s hs => (hc i s hs).1.differentiableWithinAt
  · intro s hs he
    have hn : ∏ i ∈ S, C i s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hc i s hs).2
    exact hz s hs ((mul_eq_zero.mp he).resolve_right hn)
  · intro s hs
    have h0 : 0 < s.re := lt_trans zero_lt_one hs
    have hprod : HasProd (fun i => C i s) (∏ i ∈ S, C i s) := by
      apply hasProd_prod_of_ne_finset_one
      intro i hi
      have h : ∀ t, P t i = Q t i := by simpa [S] using hi
      exact (congrArg (fun x => x / P s i) (h s).symm).trans (div_self (uP i s h0).2)
    have he : (fun i => P s i * C i s) = Q s := funext fun i =>
      mul_div_cancel₀ _ (uP i s h0).2
    rw [mul_div_right_comm, ← he]
    exact (hp s hs).mul hprod

-- No spectral or convergence assumption on the finitely many exceptional primes.
private theorem finiteOrderUnit {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (A : Module.End ℂ W) (n : ℕ) (hn : 1 ≤ n) (ha : A ^ n = 1)
    {p : ℕ} (hp : p.Prime) :
    rightUnit (fun s => (LinearMap.det (1 - (p : ℂ) ^ (-s) • A))⁻¹) := by
  intro s hs
  have hz : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hs)
  obtain ⟨w, -, hw⟩ := hasSumEqLinearMap A n hn ha hz
  have ne : LinearMap.det (1 - (p : ℂ) ^ (-s) • A) ≠ 0 :=
    fun h => Complex.exp_ne_zero w (hw.trans (by rw [h, inv_zero]))
  refine ⟨DifferentiableAt.inv ?_ ne, inv_ne_zero ne⟩
  let b := Module.finBasis ℂ W
  have de : DifferentiableAt ℂ (fun t : ℂ => (p : ℂ) ^ (-t)) s :=
    differentiableAt_id.neg.const_cpow (.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
  simp_rw [← LinearMap.det_toMatrix b, map_sub, LinearMap.toMatrix_one, map_smul,
    Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_finsetProd
  intro i _
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact (differentiableAt_const _).sub (de.mul_const _)

-- At a rational prime outside the discriminant, the specified arithmetic
-- Frobenius acts on the entire space. Use j = 0 in the residue-power test.
private theorem fullFactor {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ Gal(M/ℚ) W)
    (v : HeightOneSpectrum (𝓞 ℚ)) (g : Gal(M/ℚ))
    (hd : ¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ discr M)
    (good : ∃ Q : Ideal (𝓞 M), Q.IsPrime ∧ (Ideal.absNorm v.asIdeal : 𝓞 M) ∈ Q ∧
      ∀ x : 𝓞 M, g • x - x ^ Ideal.absNorm v.asIdeal ∈ Q) :
    IsEulerFactor ρ v (fun z => LinearMap.det (1 - z • ρ g)) := by
  obtain ⟨Q, hQ, hm, hg⟩ := good
  have hp := idealAbsNorm_8 v
  have above : Q ∈ (Ideal.span {(Ideal.absNorm v.asIdeal : ℤ)}).primesOver (𝓞 M) :=
    ⟨hQ, Arithmetic.liesOver hp hm⟩
  have htop : inertiaInvariants ρ Q = ⊤ := by
    apply top_unique
    intro x _
    apply (Representation.mem_invariants _ _).mpr
    intro τ
    have eq : (τ : Gal(M/ℚ)) = g ^ 0 :=
      (ExpandCondition.powIff_21 hp hd above ((isArithFrobAt_iff hp hm).mpr hg) 0 τ).mp
        (fun y => by rw [pow_zero, pow_one]; exact τ.2 y)
    change ρ τ.val x = x
    rw [eq, pow_zero, map_one, Module.End.one_apply]
  let e := LinearEquiv.ofTop _ htop
  let A := e.symm.toLinearMap ∘ₗ ρ g ∘ₗ e.toLinearMap
  refine ⟨Q, hQ, ((HermiteCondition.isPrimeIffIdeal v Q).mpr above).2, g, ?_, A, ?_, ?_⟩
  · intro x
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact hg x
  · intro x
    exact e.apply_symm_apply (ρ g (e x))
  · intro z
    change LinearMap.det (1 - z • ρ g) = _
    rw [← LinearMap.det_conj (1 - z • ρ g) e.symm]
    rfl

private theorem factorUnit {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Gal(M/ℚ) W) (v : HeightOneSpectrum (𝓞 ℚ))
    {P : ℂ → ℂ} (hp : IsEulerFactor ρ v P) :
    rightUnit (fun s => (P ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) := by
  obtain ⟨Q, -, -, σ, -, A, hA, e⟩ := hp
  have hpow (k : ℕ) : ∀ x, ((A ^ k) x : W) = ρ (σ ^ k) x := by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, hA, ih, pow_succ', map_mul, Module.End.mul_apply]
  have ha : A ^ orderOf σ = 1 := by
    ext x
    rw [hpow, pow_orderOf_eq_one, map_one]
    rfl
  simp_rw [e]
  exact finiteOrderUnit A _ (orderOf_pos σ) ha (idealAbsNorm_8 v)

-- Restrict GalQ to an arbitrary finite normal field embedded in Qbar.
private theorem restrictFrob {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    [Algebra M Qbar] [IsScalarTower ℚ M Qbar] {p : ℕ} {σ : GalQ}
    (h : IsFrobenius p σ) :
    ∃ Q : Ideal (𝓞 M), Q.IsPrime ∧ (p : 𝓞 M) ∈ Q ∧
      ∀ x : 𝓞 M, (AlgEquiv.restrictNormalHom M σ) • x - x ^ p ∈ Q := by
  obtain ⟨P, hP, hm, hf⟩ := h
  have he (x : 𝓞 M) : algebraMap (𝓞 M) (𝓞 Qbar) (AlgEquiv.restrictNormalHom M σ • x) =
      σ • algebraMap (𝓞 M) (𝓞 Qbar) x :=
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes σ M x)
  exact ⟨P.under _, inferInstance, by simpa, fun x => by simpa [he] using hf _⟩

private theorem restrictionKernel (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    [Algebra M Qbar] [IsScalarTower ℚ M Qbar] :
    ((AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := Qbar) M).ker : Set GalQ) ∈ 𝓝 1 := by
  rw [AlgEquiv.ker_restrictNormalHom]
  have : FiniteDimensional ℚ (IsScalarTower.toAlgHom ℚ M Qbar).fieldRange :=
    (IsScalarTower.toAlgHom ℚ M Qbar).equivFieldRange.toLinearEquiv.finiteDimensional
  exact (IntermediateField.fixingSubgroup_isOpen _).mem_nhds (one_mem _)

-- Matrix coordinates for the kernel representation, including rank zero.
private theorem matrixFixed {H : Type} [Group H] {Z : GaussianFoundations.Flow}
    {W : Type} [AddCommGroup W] [Module ℂ W] {d : ℕ} (b : Module.Basis (Fin d) ℂ W)
    (ρ : Representation ℂ H W) (q : Z.ker →* H) (sur : Function.Surjective q)
    (π : Z.ker →ₜ* Matrix (Fin d) (Fin d) ℂ)
    (eq : ∀ x, π x = LinearMap.toMatrix b b (ρ (q x))) :
    Frozen.fixedDim π = Module.finrank ℂ ρ.invariants := by
  have ht : (⨅ x, LinearMap.ker (π x - 1).toLin') =
      ρ.invariants.map b.equivFun.toLinearMap := by
    ext y
    obtain ⟨w, rfl⟩ := b.equivFun.surjective y
    rw [Submodule.mem_iInf, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
      Representation.mem_invariants, sur.forall]
    refine forall_congr' fun x => ?_
    rw [LinearMap.mem_ker, map_sub, Matrix.toLin'_one, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero, eq, Matrix.toLin'_apply, Module.Basis.equivFun_apply,
      LinearMap.toMatrix_mulVec_repr]
    exact b.equivFun.injective.eq_iff
  unfold Frozen.fixedDim
  rw [ht, LinearEquiv.finrank_map_eq]

private theorem matrixDet {W : Type} [AddCommGroup W] [Module ℂ W] {d : ℕ}
    (b : Module.Basis (Fin d) ℂ W) (A : Module.End ℂ W) (z : ℂ) :
    (1 - z • LinearMap.toMatrix b b A).det = LinearMap.det (1 - z • A) := by
  rw [← LinearMap.det_toMatrix b, map_sub, map_smul, LinearMap.toMatrix_one]

private noncomputable def packetFactor {H : Type} [Group H] {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ H W) (k : ℕ) (g : ℕ → H) (s : ℂ) (p : Nat.Primes) : ℂ :=
  if k ≤ p.val then (LinearMap.det (1 - (p.val : ℂ) ^ (-s) • ρ (g p.val)))⁻¹ else 1

private theorem packetUnit {H : Type} [Group H] [Finite H] {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ H W) (k : ℕ) (g : ℕ → H) (p : Nat.Primes) :
    rightUnit (fun s => packetFactor ρ k g s p) := by
  by_cases h : k ≤ p.val
  · simp only [packetFactor, ite_eq_left h]
    exact finiteOrderUnit (ρ (g p.val)) _ (orderOf_pos (g p.val))
      (by rw [← map_pow, pow_orderOf_eq_one, map_one]) p.property
  · simp only [packetFactor, ite_eq_right h]
    exact fun _ _ => ⟨differentiableAt_const _, one_ne_zero⟩

-- Pad the GLN product by 1 below the cutoff and read the phase in H.
private theorem fromHyp {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H]
    [IsTopologicalGroup H] [CompactSpace H] [TopologicalSpace.MetrizableSpace H]
    {q : Onto (.prod GalQ) (.prod H)} {k : ℕ} {Fr : ℕ → Flow.prod H}
    (h : Frozen.Hyp q k Fr) {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ H W) :
    Frozen.RightProduct (packetFactor ρ k (fun p => Flow.snd H (Fr p)))
      (Module.finrank ℂ ρ.invariants) := by
  let b := Module.finBasis ℂ W
  let u : (Flow.prod H).ker →ₜ* H :=
    (Flow.snd H).comp ⟨Subgroup.subtype _, continuous_subtype_val⟩
  have onto : Function.Surjective u.toMonoidHom :=
    fun g => ⟨⟨Flow.inr H g, Flow.pos_inr g⟩, rfl⟩
  let π₀ : H →ₜ* Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
    ⟨(LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ, continuous_of_discreteTopology⟩
  let π := π₀.comp u
  have eq (x) : π x = LinearMap.toMatrix b b (ρ (u.toMonoidHom x)) := rfl
  obtain ⟨F, d, z, prod⟩ := h.2.1 _ π
  rw [matrixFixed b ρ u.toMonoidHom onto π eq] at prod
  refine ⟨F, d, z, fun s hs => ?_⟩
  let j : {p : ℕ // p.Prime ∧ k ≤ p} → Nat.Primes := fun p => ⟨p.val, p.property.1⟩
  have inj : Function.Injective j := fun _ _ he => Subtype.ext (congrArg (fun v : Nat.Primes => v.val) he)
  refine (inj.hasProd_iff ?_).mp ((prod s hs).congr_fun ?_)
  · intro p hp
    have hn : ¬ k ≤ p.val := fun hk => hp ⟨⟨p.val, p.property, hk⟩, rfl⟩
    simp [packetFactor, hn]
  · intro p
    have ph : u.toMonoidHom ⟨(Flow.prod H).phase (Fr p.val), (Flow.prod H).pos_phase _⟩ =
        Flow.snd H (Fr p.val) := by
      change Flow.snd H ((Flow.prod H).phase (Fr p.val)) = _
      rw [Flow.phase_apply, map_mul, Flow.snd_real, one_mul]
    change packetFactor ρ k (fun p => Flow.snd H (Fr p)) s (j p) = _
    simp only [j, packetFactor, ite_eq_left p.property.2,
      Frozen.localFactors, eq, ph, matrixDet]

private def finiteProducts : Prop :=
  ∀ (H : Type) [Group H] [Finite H] (r : GalQ →* H), Function.Surjective r →
    (r.ker : Set GalQ) ∈ 𝓝 1 →
    ∃ (k : ℕ) (g : ℕ → H),
      (∀ᶠ p : Nat.Primes in cofinite, ∃ σ, IsFrobenius p σ ∧ r σ = g p) ∧
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (ρ : Representation ℂ H W),
        Frozen.RightProduct (packetFactor ρ k g) (Module.finrank ℂ ρ.invariants)

private theorem specializePackets {L : Lin} [World L] [Sheaves L] [Places L]
    {Θ : Integers.Theta L} {N : Cover Θ (.prod GalQ)}
    (hp : Frozen.ArithmeticPackets N) : finiteProducts := by
  obtain ⟨_, _, _, _, _, _, -, -, -, quotients⟩ := hp
  intro H _ _ r sur ho
  let topH : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  have c : Continuous r := continuous_of_tendsto_nhds_one r
    (tendsto_const_nhds.congr' (show (fun _ : GalQ => (1 : H)) =ᶠ[𝓝 1] r from
      (show ∀ᶠ σ in 𝓝 (1 : GalQ), r σ = 1 from ho).mono fun _ e => e.symm))
  let f : Flow.prod GalQ →ₜ* Flow.prod H :=
    ⟨(Flow.prod GalQ).posHom.prod (r.comp (Flow.snd GalQ).toMonoidHom),
      (Flow.prod GalQ).continuous_pos.prodMk (c.comp (Flow.snd GalQ).continuous)⟩
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨σ, hσ⟩ := sur (Flow.snd H z)
    exact ⟨(Flow.prod GalQ).real ((Flow.prod H).pos z) * Flow.inr GalQ σ,
      Flow.prod_ext (by change (Flow.prod GalQ).pos _ = _; simp)
        (by change r (Flow.snd GalQ _) = _; simp [hσ])⟩
  let q : Onto (.prod GalQ) (.prod H) := ⟨f, onto, fun _ => rfl⟩
  have lie : (Flow.prod H).Lie := by
    apply lie_iff.mpr
    refine noSmallSubgroups_of_injective
      ((Flow.snd H).comp ⟨Subgroup.subtype _, continuous_subtype_val⟩)
      (fun a b h => Subtype.ext (Flow.prod_ext (Eq.trans a.2 (Eq.symm b.2)) h)) ?_
    exact ⟨{1}, by simp, fun S h => S.eq_bot_iff_forall.mpr h⟩
  obtain ⟨_, _, _, k, Fr, -, -, -, -, -, -, -, -, h⟩ := quotients q lie
  refine ⟨k, fun p => Flow.snd H (Fr p), ?_, fun W _ _ _ ρ => fromHyp h ρ⟩
  filter_upwards [h.2.2 H r (Flow.snd H).toMonoidHom ho (fun _ => rfl)] with p ⟨σ, hσ, hc⟩
  obtain ⟨y, hy⟩ := isConj_iff.mp hc.symm
  obtain ⟨τ, rfl⟩ := sur y
  exact ⟨_, hσ.conj τ, by rw [map_mul, map_mul, map_inv]; exact hy⟩

-- The norm equivalence lets us compare both products on the same index type.
private noncomputable def normPrime : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes :=
  Equiv.ofBijective (fun v => ⟨Ideal.absNorm v.asIdeal, idealAbsNorm_8 v⟩)
    ⟨fun _ _ h => injectiveGtIdeal (congrArg (fun p : Nat.Primes => p.val) h),
     fun p => by
       obtain ⟨v, hv⟩ := idealEqP_2 p.property
       exact ⟨v, Subtype.ext hv⟩⟩

private def rightSeries (Z : ℂ → ℂ) (r : ℕ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | 0 < s.re} ∧
    (∀ s : ℂ, 0 < s.re → F s = 0 → s.re = 1 / 2) ∧
    ∀ s : ℂ, 1 < s.re → Z s = F s / (s - 1) ^ r

private theorem rationalSeries (packets : finiteProducts)
    {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Gal(M/ℚ) W) :
    rightSeries (fun s => Complex.exp (artinLSeries_6 (isCyclotomicExtensionGalEquivZMod ρ) s))
      (Module.finrank ℂ ρ.invariants) := by
  classical
  let emb : Algebra M Qbar := (IsAlgClosed.lift (R := ℚ) (S := M) (M := Qbar)).toRingHom.toAlgebra
  have : IsScalarTower ℚ M Qbar := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let r : GalQ →* Gal(M/ℚ) := AlgEquiv.restrictNormalHom M
  obtain ⟨k, g, frob, prod⟩ := packets _ r (AlgEquiv.restrictNormalHom_surjective Qbar)
    (restrictionKernel M)
  let good := fun v : HeightOneSpectrum (𝓞 ℚ) =>
    (¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ discr M) ∧
      ∃ σ, IsFrobenius (Ideal.absNorm v.asIdeal) σ ∧ r σ = g (Ideal.absNorm v.asIdeal)
  have eventual : ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite, k ≤ Ideal.absNorm v.asIdeal ∧ good v := by
    have hk : ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite, k ≤ Ideal.absNorm v.asIdeal :=
      injectiveGtIdeal.tendsto_cofinite.eventually
        (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop k)
    have hd : ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite,
        ¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ discr M := by
      simpa only [Filter.eventually_cofinite, not_not] using heightOneSpectrumDvdDiscr M
    filter_upwards [hk, hd, normPrime.injective.tendsto_cofinite.eventually frob]
      with v hv nd hr using ⟨hv, nd, hr⟩
  -- At the other places choose a genuine inertia factor, even below k.
  have factors (v : HeightOneSpectrum (𝓞 ℚ)) :
      ∃ P, IsEulerFactor ρ v P ∧
        (good v → ∀ z, P z = LinearMap.det (1 - z • ρ (g (Ideal.absNorm v.asIdeal)))) := by
    by_cases h : good v
    · obtain ⟨nd, σ, hσ, he⟩ := h
      refine ⟨_, fullFactor ρ v (g (Ideal.absNorm v.asIdeal)) nd ?_, fun _ _ => rfl⟩
      rw [← he]
      exact restrictFrob hσ
    · obtain ⟨P, hP⟩ := existsIsEulerFactor ρ v
      exact ⟨P, hP, fun h' => (h h').elim⟩
  choose P hP matchP using factors
  let D := fun (s : ℂ) (v : HeightOneSpectrum (𝓞 ℚ)) => packetFactor ρ k g s (normPrime v)
  have dp : Frozen.RightProduct D (Module.finrank ℂ ρ.invariants) := by
    obtain ⟨F, d, z, h⟩ := prod W ρ
    exact ⟨F, d, z, fun s hs => normPrime.hasProd_iff.mpr (h s hs)⟩
  let Q := fun (s : ℂ) (v : HeightOneSpectrum (𝓞 ℚ)) => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹
  have agrees : ∀ᶠ v in cofinite, ∀ s, D s v = Q s v := by
    filter_upwards [eventual] with v ⟨hk, hv⟩ s
    have he : (normPrime v).val = Ideal.absNorm v.asIdeal := rfl
    simp only [D, Q, packetFactor, he, ite_eq_left hk, matchP v hv]
  obtain ⟨F, d, z, h⟩ := changeFactors dp (fun v => packetUnit ρ k g (normPrime v))
    (fun v => factorUnit ρ v (hP v)) agrees
  exact ⟨F, d, z, fun s hs => (hasProdGtIdeal ρ P hP hs).unique (h s hs)⟩

-- Induce to a finite Galois overfield of ℚ. The character formula
-- transports the logarithmic series, and the invariant exponent is unchanged.
private theorem inducedSeries (packets : finiteProducts)
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) :
    rightSeries (fun s => Complex.exp (artinLSeries_6 (isCyclotomicExtensionGalEquivZMod ρ) s))
      (Module.finrank ℂ ρ.invariants) := by
  obtain ⟨M, _, _, _, _, _, _, _⟩ := MulLeMulOfNonnegLeftCeilMonoTheory.isAlgebraicIdentity K L
  obtain ⟨W, _, _, _, τ, hc, hr⟩ :=
    MulLeMulOfNonnegLeftCeilMonoTheory.characterEqFinrank (M := M) submoduleCharacterIdentity ρ
  have he : isCyclotomicExtensionGalEquivZMod τ = galInProof_5 M ρ := funext hc
  obtain ⟨F, d, z, hp⟩ := rationalSeries packets τ
  refine ⟨F, d, z, fun s hs => ?_⟩
  change Complex.exp (artinLSeries_6 (isCyclotomicExtensionGalEquivZMod ρ) s) = _
  rw [unfoldEqInProof_13 (M := M) ρ hs, ← he, ← hr]
  exact hp s hs

-- The one-dimensional trivial representation over K induces the
-- permutation character over ℚ. Its invariant rank is exactly one.
private theorem zetaInput (packets : finiteProducts) :
    ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf := by
  intro K _ _
  let τ := Representation.trivial ℂ Gal(K/K) ℂ
  have he : isCyclotomicExtensionGalEquivZMod τ = fun _ => 1 := by
    funext g
    change LinearMap.trace ℂ ℂ 1 = 1
    rw [LinearMap.trace_one, Module.finrank_self, Nat.cast_one]
  have hr : Module.finrank ℂ τ.invariants = 1 := by
    have top : τ.invariants = ⊤ :=
      top_unique fun x _ => (Representation.mem_invariants _ _).mpr fun _ => rfl
    rw [top, finrank_top, Module.finrank_self]
  obtain ⟨F, d, z, hp⟩ := inducedSeries packets τ
  refine ⟨F, d.mono (fun s hs => lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hs), ?_, ?_⟩
  · intro s hs
    have hn : s - 1 ≠ 0 := sub_ne_zero.mpr (by
      intro e
      subst s
      norm_num at hs)
    have eq := hp s hs
    change Complex.exp (artinLSeries_6 (isCyclotomicExtensionGalEquivZMod τ) s) = _ at eq
    rw [he, expEqDedekindZeta (K := K) (L := K) hs, hr, pow_one] at eq
    rw [eq, mul_div_cancel₀ _ hn]
  · intro s hs h
    exact hs.ne (z s (by linarith) h).symm

private theorem rightArtin (packets : finiteProducts)
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hP : ∀ v, IsEulerFactor ρ v (P v)) :
    Frozen.RightProduct (fun s v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (Module.finrank ℂ ρ.invariants) := by
  obtain ⟨F, d, z, hp⟩ := inducedSeries packets ρ
  refine ⟨F, d, z, fun s hs => ?_⟩
  rw [← hp s hs]
  exact hasProdGtIdeal ρ P hP hs

-- Gluing as in v3-17 §7.2. Use F even at common zeros of f and g.
private theorem glue {ι : Type} {P : ℂ → ι → ℂ} {r : ℕ}
    (right : Frozen.RightProduct P r) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hgz : ∀ s : ℂ, g s = 0 → s.re = 1 / 2)
    (hQ : ∀ s : ℂ, 1 < s.re → HasProd (P s) (f s / (g s * (s - 1) ^ r))) :
    ∃ U : ℂ → ℂ, Differentiable ℂ U ∧
      (∀ s : ℂ, 0 < s.re → U s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re → HasProd (P s) (U s / (s - 1) ^ r) := by
  obtain ⟨F, hF, hZ, hP⟩ := right
  have op : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have he : f =ᶠ[𝓝 (2 : ℂ)] (fun s => F s * g s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    have hs1 : s ≠ 1 := by
      intro h
      subst s
      norm_num at hs
    have hpow := pow_ne_zero r (sub_ne_zero.mpr hs1)
    have hn : g s ≠ 0 := fun h => by linarith [hgz s h]
    have eq := (hQ s hs).unique (hP s hs)
    rw [div_eq_div_iff (mul_ne_zero hn hpow) hpow, ← mul_assoc] at eq
    exact mul_right_cancel₀ hpow eq
  have eq : Set.EqOn f (fun s => F s * g s) {s : ℂ | 0 < s.re} :=
    (hf.differentiableOn.analyticOnNhd op).eqOn_of_preconnected_of_eventuallyEq
      ((hF.mul hg.differentiableOn).analyticOnNhd op)
      (convex_halfSpace_re_gt 0).isPreconnected
      (show (0 : ℝ) < (2 : ℂ).re by norm_num) he
  let U := fun s : ℂ => if 0 < s.re then F s else f s / g s
  have hu (s : ℂ) (hs : 0 < s.re) : U s = F s := by simp [U, hs]
  refine ⟨U, ?_, fun s hs h => hZ s hs ((hu s hs).symm.trans h), fun s hs => ?_⟩
  · intro s
    by_cases h : 0 < s.re
    · apply (hF.differentiableAt (op.mem_nhds h)).congr_of_eventuallyEq
      filter_upwards [op.mem_nhds h] with t ht using hu t ht
    · have hn : g s ≠ 0 := fun heq => by linarith [hgz s heq]
      apply ((hf s).div (hg s) hn).congr_of_eventuallyEq
      filter_upwards [hg.continuous.continuousAt.eventually_ne hn] with t ht
      change U t = f t / g t
      by_cases h' : 0 < t.re
      · rw [hu t h', eq (show t ∈ {z : ℂ | 0 < z.re} from h'), mul_div_cancel_right₀ _ ht]
      · simp [U, h']
  · rw [hu s (by linarith)]
    exact hP s hs

theorem frozenCore : Frozen.Statement := by
  intro L _ _ _ _ Θ N hp toQuotient toZeta
  have packets := specializePackets hp
  have z := zetaInput packets
  refine ⟨?_, toZeta z⟩
  intro K E _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨f, g, hf, hg, -, hgz, -, hQ, -⟩ := toQuotient z K E V ρ P hP
  exact glue (rightArtin packets ρ P hP) hf hg hgz hQ
