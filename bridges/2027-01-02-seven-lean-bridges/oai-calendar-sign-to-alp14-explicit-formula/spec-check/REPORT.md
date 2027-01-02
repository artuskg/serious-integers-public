# Independent Blind Specification Audit — Claim C1 (`Frozen.Statement`)

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

## 1. Packet Integrity Verification
Verified [path withheld] via `shasum -a 256 -c SHA256SUMS` (all `OK`):
- `CLAIM.md`: `ef91de88996f1184dd9f6c9161f4d51df075ea69e8465ff20ef993baf8a6ca1c`
- `Frozen.lean`: `cedeba4be203a71e71acbb490da2d00739a40b579fd61dde5ccfca29ba9e2a97`
- `TYPES.txt`: `8521e1a01698d4f7bbe8fd2f19e699c51f8df57908e7f4b7c9d559274e63f328`

All checks were conducted strictly by plain-text inspection of the staged blind packet and the two pinned upstream Lean trees (`openai-math` and `alpoge-anon-claude`).

## 2. Executive Summary
`Frozen.Statement` says exactly what `CLAIM.md` states—no weaker and no narrower. Across all seven conjuncts (`FiniteLaw`, `PrimeBridge`, `PoleProducts`, `Accounting`, `Expansion`, `Selection`, `Sign`), every quantifier, typeclass hypothesis, coercion, sign convention, group-multiplication order, normalization constant, and upstream symbol unfolding aligns with `CLAIM.md` and feeds `Frozen.Consumer` cleanly through the kernel-checked theorem `Frozen.adapter : Statement → Consumer`.

## 3. Conjunct-by-Conjunct Specification & Unfolding Audit

### 3.1 `FiniteLaw`
- **Formal statement**:
  `∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] [Places M] (p : Nat.Primes) (j : ℕ) (f : Gal(M/ℚ) → ℝ), (if p ∈ clean M then (Common.frobLaw M p (j : ℤ)).expect f else 0) = ∑ g : Gal(M/ℚ), ZeroFreeHalfPlane.frobeniusWeight M g p.val * f (g ^ j)`.
- **Unfolding check**:
  1. In `OAI` (`BSD/P1/Bands/Score.lean` and `BSD/Discrim.lean`), `p ∈ clean M` unfolds to `∀ v : FPlace M, v.p = p → v.ramificationIdx ℚ = 1`, which by `not_dvd_discr_iff_ramificationIdx` is equivalent to `¬ (p.val : ℤ) ∣ discr M`.
  2. In `P` (`FrobeniusWeight.lean`), `frobeniusWeight M g p.val` guards on `p.val.Prime ∧ ¬ (p.val : ℤ) ∣ discr M`. Thus when `p ∉ clean M`, both LHS and RHS evaluate identically to `0` (even at `j = 0`).
  3. When `p ∈ clean M`, `Common.frobLaw M p (j : ℤ)` averages `(w.1.frobDist ℚ (j : ℤ)).expect f` uniformly over `AbovePrime M p = {w : FPlace M // w.below ℚ = ratPlace p}` (`PlaceLaws.lean`). By `frobDist_unram` (`BSD/P1/Places.lean`), unramified inertia collapses `w.1.frobDist ℚ (j : ℤ)` to `Law.point (w.1.frobOver ℚ ^ (j : ℤ))`, where `w.1.frobOver ℚ ^ (j : ℤ) = w.1.frobOver ℚ ^ j` (`zpow_natCast`).
  4. **Frobenius convention alignment**: `OAI` (`BSD/FPlace/Relative.lean`) defines `frobOver ℚ` via `arithFrobAt (𝓞 ℚ) Gal(M/ℚ) w.asIdeal` (`IsArithFrobAt (𝓞 ℚ)`), while `P` (`FrobeniusWeight.lean`) counts primes `P ∈ (Ideal.span {(p.val : ℤ)}).primesOver (𝓞 M)` satisfying `IsArithFrobAt ℤ g P`. Because `𝓞 ℚ ≃+* ℤ` and residue cardinalities over `𝓞 ℚ` and `ℤ` are both `p.val`, both trees use **arithmetic** Frobenius (`x ↦ x^p mod P`), and by `isMaximalHprimeEq` (`CardEqUniv.lean`) this element of `Gal(M/ℚ)` is unique at unramified primes. Grouping `AbovePrime M p` fiberwise by `g = w.1.frobOver ℚ` recovers `frobeniusWeight M g p.val` identically.

### 3.2 `PrimeBridge`
- **Formal statement**:
  `∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] [Places M] (T : ℝ) (F : Gal(M/ℚ) → ℝ → ℝ), 0 < T → BVTest F → (∀ g t, t ∉ Set.Icc 0 T → F g t = 0) → dg M * pSum M (cut M) F F = iicExp (ZeroFreeHalfPlane.frobeniusWeight M) 0 T 0 (expInProof_33 F)`.
- **Unfolding check**:
  1. `BVTest F` (`BSD/P1/FourierBasic.lean`) bundles `HasCompactSupport (F g)` and `BoundedVariationOn (F g) Set.univ` for each `g`.
  2. On the LHS, `dg M = (Module.finrank ℚ M : ℝ) = (Nat.card Gal(M/ℚ) : ℝ)` cancels `(Nat.card Gal(M/ℚ) : ℝ)⁻¹` inside `(Law.uniform Gal(M/ℚ)).expect` in `corr` (`FourierDefs.lean`). `cut M = {j : Nat.Primes × ℕ+ | j.1 ∈ clean M}` restricts to unramified primes and powers `k ≥ 1`.
  3. On the RHS (`ExplicitFormula/Target.lean`), `iicExp sh 0 T 0 (expInProof_33 F)` sets prime cutoff `K0 = 0` (`p.Prime ∧ 0 < p`, excluding no primes) and damping `δ = 0` (`exp(-(0 * j * log p)) = 1`).
  4. Using `expInProof_33 F τ u = exp(u / 2) * F τ u`, the kernel weight `exp((u - y)/2) * exp(u/2) * exp(-u) = exp(-y/2)` (`expIdentity_296` in `HasSumGtLog.lean`) times `log p` matches `primeWeight (p, j) = log p * exp(-(j * log p)/2)`.
  5. **Group side, shift sign, and support cutoffs**: In `OAI`, `corr` integrates `F τ x * F (a * τ) (x + y)` over `x ∈ ℝ`; substituting `u = x + y` gives `∫ u : ℝ, F τ (u - y) * F (c^j * τ) u` with left multiplication `c^j * τ`, matching `P`'s `f τ (u - j * log p) * f (c^j * τ) u`. Because `F` vanishes outside `[0, T]` and Lebesgue measure on `ℝ` is atomless (`Icc 0 T =ᵐ Ioc 0 T`), the whole-line integral equals `∫ u in (0 : ℝ)..T` (`0 < T`), and every `(p, j)` with `j * log p > T` forces `u - j * log p < 0` on `u ∈ [0, T]`, so truncating to `p ≤ ⌊exp T⌋₊` and `1 ≤ j ≤ ⌊T / log p⌋₊` drops only identically zero integrals.

### 3.3 `PoleProducts`
- **Formal statement**:
  `∀ (M : Type) [Field M] [NumberField M] (a b : Gal(M/ℚ)) (U V : Window), (U.slot a).μ * (V.slot b).ell = U.amp * V.amp * growTerm U.θ V.θ (V.t - U.t) ∧ (U.slot a).ell * (V.slot b).μ = U.amp * V.amp * decayTerm U.θ V.θ (V.t - U.t)`.
- **Unfolding check**:
  From `Window.lean`, `Slot.lean`, and `HBand.lean`, any `W : Window` has `W.θ ∈ [0, 1/100]` (`1 - W.θ > 0`, `3/2 + W.θ > 0`), `W.band = [e^{W.t}(1 - W.θ), e^{W.t}(3/2 + W.θ)]`, `(W.slot c).μ = W.m * e^{-W.t} * massD W.θ = W.amp * e^{-W.t/2} * massD W.θ`, and `(W.slot c).ell = W.m * ell W.θ = W.amp * e^{W.t/2} * ell W.θ`. Multiplying gives exact exponents `e^{(V.t - U.t)/2}` (`growTerm`) and `e^{-(V.t - U.t)/2}` (`decayTerm`). Omitting `[IsGalois ℚ M] [Places M]` makes `PoleProducts` slightly more general (not weaker or narrower) since `Window.slot` requires neither.

### 3.4 `Accounting` (with `J`, `bill`, `Budget`)
- **Formal statement**:
  For all `M` (`[Field M] [NumberField M] [IsGalois ℚ M] [Places M]`) and `C : Calendar M`, `Budget C (J (frobeniusWeight M))` holds with bound `(C.C + 22) * (1 + ∑ t ∈ s, t * amplitude t (n t) ^ 2)` and exact anchored identity `bill C (J (frobeniusWeight M)) s n g = dg M * pSum M (cut M) (L.test U) (L.test U) - ∑ t ∈ U, (L t).pole (L.rate U)` on every allowed (`∀ t ∈ s, Allowed C.T t (n t)`) separated (`Calendar.Separate s`) schedule `s`, where `L = C.plan n g` and `U = insert 0 s`.
- **Unfolding check**:
  1. For `i < j` in `U = insert 0 s`, `Calendar.separate` implies `j - i ≥ 3`, and `(w i).θ, (w j).θ ∈ [0, 1/100]` implies `bandSet θ ⊆ [-1, 1]` (`BandsTransform.lean`), so `unitBand u 1 1` is supported in `(0, 2)` and `unitBand v (1 + (j - i)) c` in `(j - i, j - i + 2) ⊆ (3, j - i + 2)`, both inside `[0, (j - i) + 2]`.
  2. In `corr`, `F_i τ z * F_j (a * τ) (z + y)` is nonzero only at `τ = (L i).color` and `a * (L i).color = (L j).color`, i.e., `a = (L j).color * ((L i).color)⁻¹`—matching the exact right-quotient order in `bill` even for non-abelian `Gal(M/ℚ)`.
  3. Expanding `∑ t ∈ U, (L t).pole (L.rate U) = ∑ t ∈ U, ((∑ s' ∈ U, (L s').μ)/dg M - (L t).μ/dg M) * (L t).ell` sums `(L s').μ * (L t).ell / dg M` over all ordered off-diagonal pairs `s' ≠ t`, which pairs `i < j` into `((L i).μ * (L j).ell + (L i).ell * (L j).μ) / Fintype.card Gal(M/ℚ)` and matches `J`'s subtracted `(growTerm + decayTerm) / Fintype.card G` via `PoleProducts`. Combining the identity with `Calendar.bound` (`Calendar.lean`) yields `Budget`.

### 3.5 `Expansion` (with `shape`, `W`, `Uniform`)
- **Formal statement**:
  `∀ (G : Type) [Group G] [Fintype G] (sh : G → ℕ → ℝ), ZeroFreeHalfPlane.PrimeCondition_3 sh → ∀ D : MatrixInProof_3 sh, Uniform (J sh) D.aevalIdentity_4`.
- **Unfolding check**:
  1. `Uniform K θ` requires `(∀ c : G, Summable (fun t : ℝ => ‖θ t c‖ / (1 + |t|) ^ 2))` and `∀ (A : Finset ℝ) (ε : ℝ), 0 < ε → ∃ (S : Finset ℝ) (X : ℝ), 0 ∈ S ∧ A ⊆ S ∧ (∀ t ∈ S, -t ∈ S) ∧ 3 ≤ X ∧ ∀ (c : G) (u v x : ℝ), u ∈ Set.Icc 0 (1/100) → v ∈ Set.Icc 0 (1/100) → X ≤ x → ‖(K c u v x : ℂ) + ∑ t ∈ S, θ t c * W u v t * Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)‖ ≤ ε`.
  2. In `IicExpEqExp.lean` (`MatrixInProof_3.iicExpEqExp`), the explicit formula decomposes `iicExp` into: (i) the `s = 1` pole product (whose `(U, V)` cross-term as `δ → 0⁺` equals `(growTerm u v x + decayTerm u v x) / |G|`, subtracted off in `J`), (ii) the `((1/2 + t I - 1)⁻¹).re` integral (whose `(U, V)` cross-term decays to `0` uniformly for `u, v ∈ [0, 1/100]` as `x → +∞`), and (iii) `- 1/(2π) * D.expBoundConjIdentity`.
  3. Because `cexpInProof_4 (x + 2) (unitBand u 1 1 1) t = e^{i t} * shape u t` and `cexpInProof_4 (x + 2) (unitBand v (1 + x) c c) t = e^{i t (1 + x)} * shape v t`, the two off-diagonal cross-terms in `D.conjIdentity` are `Term(t) = D.coef c k * conj(shape u t) * shape v t * e^{i t x}` (at `τ = 1, σ = c`) and `conj(Term(t))` (at `τ = c, σ = c⁻¹`, via `D.hCoefEqStarRingEnd`). Integrating against `(1 / (2π)) * m_k(t_0) * (δ / (δ^2 + (t - t_0)^2))` (`∫ = π`, half-residue `1/2`), using `finsuppIdentity_8` (`D.aevalIdentity_4 (-t) c = conj(D.aevalIdentity_4 t c)`) and `bandMellin_conj` (`W u v (-t) = conj(W u v t)`), and summing over symmetric `S = -S` combines `(1/2)(Term(t) + Term(-t))` into `∑ t ∈ S, D.aevalIdentity_4 t c * W u v t * e^{i t x}` with exact `+` sign inside `‖K + ∑ ...‖ ≤ ε`.
  4. Zero-counting bounds in `FinitePlaceLeLog.lean` (`≤ L * log(2 + |n|)` zeros per unit vertical interval) ensure `Summable (fun t : ℝ => ‖D.aevalIdentity_4 t c‖ / (1 + |t|) ^ 2)`.

### 3.6 `Selection`
- **Formal statement**:
  `∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] [Places M] (C : Calendar M) (K : Gal(M/ℚ) → ℝ → ℝ → ℝ → ℝ) (θ : ℝ → Gal(M/ℚ) → ℂ), Budget C K → Uniform K θ → (∑ c, θ 0 c) = 0 → ∀ γ : ℝ, StarRingEndCondition (θ γ)`.
- **Unfolding check**:
  `StarRingEndCondition (θ γ)` (`BrauerInduction/ArtinLSeriesCondition.lean`) unfolds to `∀ φ : G → ℂ, 0 ≤ (∑ σ : G, θ γ σ * ∑ τ : G, φ (σ * τ) * conj(φ τ)).re`. Because `K` is real-valued and `W 0 0 t = ‖shape 0 t‖^2 > 0` (`bandMellin_ne_zero`), `Uniform K θ` forces `θ (-γ) c = conj(θ γ c)`. If `StarRingEndCondition (θ γ)` failed (`< 0` for some `φ`), driving a schedule `s` of `X`-separated blocks on `[T_1, T_2]` with harmonic amplitudes `~ T_1 / t` (realizing arbitrary phases via `e^{i γ t}` for `γ ≠ 0`, or shifting real `φ` by `C_0 · 1_G` into `ℝ_{> 0}^{|G|}` using `(∑ c, θ 0 c) = 0` at `γ = 0`) makes `bill C K s n g` grow as `+ c_1 (log(T_2 / T_1))^2` while the `Budget` RHS `(C.C + 22)(1 + ∑ t ∈ s, t * amplitude^2)` grows only as `O(log(T_2 / T_1))`, a contradiction as `T_2 → ∞`.

### 3.7 `Sign`
- **Formal statement**:
  `∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (D : MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight M)), (∑ σ, D.aevalIdentity_4 0 σ) = 0 → ∀ γ : ℝ, StarRingEndCondition (D.aevalIdentity_4 γ)`.
- **Unfolding check**:
  Instantiates `[Places M]` unconditionally via `Places.canonical M` (`BSD/Canonical.lean`), obtains `C : Calendar M` via `Calendar.exists_calendar M`, `PrimeCondition_3 (frobeniusWeight M)` via `primeConditionPrimeDiscr M`, `Budget` from `Accounting`, `Uniform` from `Expansion`, and concludes `StarRingEndCondition (D.aevalIdentity_4 γ)` from `Selection`.

## 4. Adversarial Attack Vector Matrix

| Attack Vector | Audit Target | Finding |
|---|---|---|
| **Casts (`ℕ`/`ℤ`/`ℝ`/`ℂ`)** | `(j : ℤ)` vs `g ^ j` in `FiniteLaw`; `p.val`; `K0 = 0 : ℕ`; `(1 / 100 : ℝ)`; `(n i : ℂ)` & `(m : ℕ)` in `Consumer` | **Clean.** `g ^ (j : ℤ) = g ^ j` in any group; `K0 = 0` keeps `p = 2`; `TYPES.txt` confirms `1 / 100`, `3 / 2`, `1 / 2` elaborate in `ℝ`/`ℂ` (no integer division); `Nat.card Gal(M/ℚ) = finrank ℚ M ≥ 1`. |
| **Truncated `-` and `/`** | `massD`, `ell`, `J`, `bill`, `Accounting`, `Nat.floor` in `iicExp`, `nrRealPlaces - card` in `Coeff.lean` | **Clean.** All subtractions/divisions in `Frozen.lean` are over `ℝ` or `ℂ` away from poles (`u ∈ [0, 1/100]`, `Fintype.card G ≥ 1`, `1 + |t| ≥ 1`, `1 < s.re`). `J` is only evaluated at `x ≥ 3` (`x + 2 ≥ 5 > 0`), so `⌊exp(x+2)⌋₊` and `⌊(x+2)/log p⌋₊` never floor negatives. |
| **Quantifier order & uniformity** | `(S, X)` in `Uniform`; `(C.C + 22)` and `C.T` in `Budget`; `∃ f` in `Consumer` | **Clean.** `∃ (S : Finset ℝ) (X : ℝ)` precedes `∀ (c : G) (u v x : ℝ)`, ensuring uniformity over `u, v ∈ [0, 1/100]` and `x ≥ X` required as `(w t).θ → 0`; `C` is fixed outside `∀ s n g`; one global entire `f` serves both clauses in `Consumer`. |
| **Implicit class assumptions** | `[Places M]`, `[IsGalois ℚ M]`, `[Algebra ℚ M]`, universe `Type 0` | **Clean.** `Places.nonempty M` proves `Nonempty (Places M)` for every number field `M : Type`; `DivisionRing.toRatAlgebra` is subsingleton; both upstream trees define `Places`, `Calendar`, and `expEqPow_2` in `Type 0`. |
| **Vacuous hypotheses / unfolding** | `clean M` vs `discr M`; `BVTest`; `MatrixInProof_3`; 7 hypotheses of `Consumer` | **Clean.** `Statement` itself is unconditional (assumes none of `Consumer`'s 7 hypotheses). Under `Consumer`'s 7 hypotheses (6 classical theorems + Dedekind-zeta GRH), `satisfier` inhabits both `Calendar M` and `MatrixInProof_3`. |
| **Downstream `Consumer` feed** | `Frozen.adapter : Statement → Consumer` vs `expEqPow_2` | **Clean.** `TYPES.txt` confirms `Frozen.Consumer` is verbatim the universal closure of `ArtinLSeries.FiniteDimensionalSubalgebraCondition.expEqPow_2` with `hE` discharged by `Sign` (dropping `hE`'s redundant nonnegativity premise). |

## 5. Control & Instance Verification

### 5.1 Given Satisfier (`Frozen.satisfier` and `Frozen.arithmeticInput`)
- **`Frozen.satisfier`** (kernel-checked in `TYPES.txt`, specialized to `Joint ℚ`): Under the seven universal premises `(hH, hR, hZ, hr, hz, ht, hMI)` of `Consumer`, `Calendar.exists_calendar M` inhabits `Calendar M`, `matrixPrimeDiscr` inhabits `D : MatrixInProof_3 (frobeniusWeight M)`, and applying `orderIdentity_6` + `valueNeZero_270` to the trivial representation `(⊤, 1)` shows `∑ σ, D.aevalIdentity_4 γ σ = (analyticOrderNatAt F (1/2 + γ I) : ℂ)` with `F(1/2) ≠ 0`. Hence `∑ σ, D.aevalIdentity_4 0 σ = 0` (the central-vanishing hypothesis of `Sign` and `Selection`) and `0 ≤ (∑ σ, D.aevalIdentity_4 γ σ).re` hold jointly.
- **`Frozen.arithmeticInput`** (unconditional at `M = ℚ`, `p = 2`): Proves `Nonempty (Calendar ℚ)`, `⟨2, Nat.prime_two⟩ ∈ clean ℚ` (`discr ℚ = 1`), and `∑ g : Gal(ℚ/ℚ), frobeniusWeight ℚ g 2 = 1`. Evaluating `FiniteLaw` on `(ℚ, 2, j, f)` gives `(Common.frobLaw ℚ 2 j).expect f = f 1 = 1 * f (1 ^ j) = ∑ g, frobeniusWeight ℚ g 2 * f (g ^ j)`.

### 5.2 Given Excluded Case (`Frozen.excluded`)
- **Clause 1 (`¬ Allowed C.T 0 1`)**: `C.large` gives `1536 = 1536 * dg ℚ ≤ C.T`, so `C.T ≤ 0` is false. This exclusion is structurally required in `Budget` and `Accounting`: `U = insert 0 s` already places the fixed anchor `Window.anchor` at `t = 0` (`C.plan n g 0 = Window.anchor.slot 1`), and allowing `0 ∈ s` would collide with the anchor while paying zero incremental cost `0 * amplitude 0 (n 0)^2 = 0`.
- **Clause 2 (`¬ (∑ _c : Gal(ℚ/ℚ), (1 : ℂ)) = 0`)**: Rejects nonzero central total `∑ c, θ 0 c ≠ 0` in `Selection`. **Tightness proof via `G = ℤ/5ℤ` Horn matrix**: Let `M = ℚ(ζ_{11})^+` (`Gal(M/ℚ) ≅ ℤ/5ℤ = {0,1,2,3,4}`), set `θ_horn t c := 0` for `t ≠ 0` and `θ_horn 0 := (1, -1, 1, 1, -1)` (central total `∑_c θ_horn 0 c = +1 ≠ 0`), and `K c u v x := -(θ_horn 0 c).re * (W u v 0).re`. Then `Uniform K θ_horn` holds with `0` error (`S = A ∪ (-A) ∪ {0}`, `X = 3`), and because the `5 × 5` Horn circulant `H_{a,b} = θ_horn 0 (b - a)` is copositive on `ℝ_{≥ 0}^5` with `H_{0,0} = 1`, for every allowed separated schedule `(s, n, g)` we have `bill C K s n g = -(1/2) Z^T H Z + (1/2) ∑_{i ∈ U} z_i^2 ≤ 1 + ∑_{t ∈ s} t * amplitude(t)^2 ≤ (C.C + 22)(1 + ∑_{t ∈ s} t * amplitude(t)^2)`, so `Budget C K` holds! Yet at `φ(k) = e^{2π i k / 5}`, `(∑_{σ,τ} θ_horn 0 σ * φ(σ + τ) * conj(φ τ)).re = 5(1 - √5) < 0`, violating `StarRingEndCondition (θ_horn 0)`. Thus `(∑ c, θ 0 c) = 0` in `Selection` is indispensable.

### 5.3 Given Boundary Case (`Frozen.boundary`)
- **`(Window.anchor.slot (1 : Gal(ℚ/ℚ))).μ = 1 / 3`**: At the boundary `t = 0, m = 1, θ = 0` (left endpoint of `θ ∈ [0, 1/100]`), `Window.anchor.band = [1, 3/2]`, so `μ = 1 * (1/1 - 1/(3/2)) = 1/3 = massD 0`, matching `PoleProducts` and supplying the exact `(1/3) / dg K` collision-rate budget in `Calendar.plan_ready.pay`.
- **`shape 0 0 ≠ 0`**: At boundary `u = 0` and central frequency `t = 0`, `shape 0 0 = bandMellin 0 (1/2) = ∫_0^{\log(3/2)} e^{-x/2} dx = 2(1 - √(2/3)) > 0`, so `W 0 0 0 = ‖shape 0 0‖^2 > 0`. More generally `bandMellin_ne_zero` guarantees `W 0 0 γ > 0` for all `γ : ℝ`, preventing `Uniform` from masking any frequency `θ γ`.

### 5.4 Own Instance (`M = ℚ(i)`, `Gal(ℚ(i)/ℚ) = {1, σ}`, `dg = 2`, `discr = -4`)
1. **`FiniteLaw` across all three splitting regimes**:
   - *Ramified (`p = 2`)*: `2 ∣ -4`, `(2) = (1 + i)^2` (`e = 2 ≠ 1`), so `2 ∉ clean ℚ(i)` and `frobeniusWeight ℚ(i) g 2 = 0`; LHS `= 0 =` RHS.
   - *Inert (`p = 3`)*: `3 ∤ -4`, `(3)` stays prime (`AbovePrime` card `1`, `e = 1, f = 2`), `(a + b i)^3 ≡ a - b i = σ(a + b i) (mod 3)` so `frobOver ℚ = σ` and `frobeniusWeight ℚ(i) σ 3 = 1`, `frobeniusWeight ℚ(i) 1 3 = 0`; LHS `= f(σ^j) =` RHS (`f(σ)` for odd `j`, `f(1)` for even `j`).
   - *Split (`p = 5`)*: `5 ∤ -4`, `(5) = (2+i)(2-i)` (`AbovePrime` card `2`, `e = 1, f = 1`), `frobOver ℚ = 1` at both places and `frobeniusWeight ℚ(i) 1 5 = 2/2 = 1`, `frobeniusWeight ℚ(i) σ 5 = 0`; LHS `= (f(1) + f(1))/2 = f(1) =` RHS.
2. **`PrimeBridge` with explicit two-box `BVTest` at `T = 3/2`**:
   Take `F = Cheb.box 1 0 (1/10) (3/10) + Cheb.box σ 0 1 (3/2)` (`BVTest F`, supported in `[1/10, 3/2] ⊆ [0, 3/2]`). Since `⌊e^{3/2}⌋₊ = 4`, only `p ∈ {2, 3}` have `log p ≤ 3/2`; `p = 2` is excluded by `cut ℚ(i)` and `frobeniusWeight ℚ(i) _ 2 = 0`, and `⌊(3/2)/log 3⌋₊ = 1` (`log 3 ≈ 1.0986`, `2 log 3 ≈ 2.197 > 3/2`), isolating the single index `(p, j) = (3, 1)`. Because `(1/10 + log 3, 3/10 + log 3) ⊂ (1, 3/2)` (`1 < log 3 < 6/5`), the overlap integral is `3/10 - 1/10 = 1/5`.
   - LHS: `dg ℚ(i) * pCorr ℚ(i) (3, 1) F F = 2 * (log 3 * e^{-log 3 / 2}) * ((1/2) * (1/5)) = log 3 / (5 √3)`.
   - RHS: `iicExp (frobeniusWeight ℚ(i)) 0 (3/2) 0 (expInProof_33 F) = log 3 * 1 * 1 * ∫_{1/10 + log 3}^{3/10 + log 3} e^{-(log 3)/2} du = log 3 / (5 √3)`. Exact match!
3. **`PoleProducts` on anchor `U = Window.anchor` (`t=0, m=1, θ=0`) and moving `V = ⟨4, 8, 0, ...⟩` (`8 e^{-2} ≈ 1.083 ≤ 2`, `3 ≤ 4`), `a = 1, b = σ`**:
   - `(U.slot 1).μ * (V.slot σ).ell = (1/3) * (8 log(3/2)) = (8/3) log(3/2) = 1 * (8 e^{-2}) * ((1/3) log(3/2) e^{4/2}) = U.amp * V.amp * growTerm 0 0 (4 - 0)`.
   - `(U.slot 1).ell * (V.slot σ).μ = log(3/2) * ((8/3) e^{-4}) = 1 * (8 e^{-2}) * (log(3/2) (1/3) e^{-4/2}) = U.amp * V.amp * decayTerm 0 0 (4 - 0)`.
