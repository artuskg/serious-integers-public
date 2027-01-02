# Specification Audit Report — `oai-calendar-budget-to-q38-and-artin` (Claim C1)

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

## 1. Executive Summary

We audited `Frozen.lean` and `TYPES.txt` in [path withheld] against `CLAIM.md` and the read-only pinned upstream Lean declarations in `openai/math` (`OAI.*`) and `project-14` (`P.*`).

- **Packet integrity**: `CLAIM.md` (`97691638...`), `Frozen.lean` (`0f3455eb...`), and `TYPES.txt` (`6102d42f...`) match packet `SHA256SUMS`.
- **Import & axiom hygiene**: Line 1 of `Frozen.lean` imports `Mathlib`; lines 2–34 import the exact 33 pinned `OAI` (19) and `project-14` (14) modules. Across `Frozen.lean` and all **1,200** `OAI.*` / `P.*` modules in its transitive import closure, there are **zero** `sorry`, `admit`, or custom `axiom` tokens, and `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Location.Landau` (line 32) is the **sole** `P1.Location.*` module imported directly or transitively.
- **Specification alignment**: `Frozen.Statement` states precisely what `CLAIM.md` states—no weaker and no narrower—and feeds `Frozen.Consumer` unconditionally via the kernel-checked theorem `Frozen.adapter : Frozen.Statement → Frozen.Consumer`.

---

## 2. Structural Alignment: `Statement`, `Consumer`, and `adapter`

### 2.1 `Frozen.Statement` (`Frozen.lean:266`, `TYPES.txt:1-3`)
`Frozen.Statement` is defined as the conjunction:
```lean
def Statement : Prop := CalendarEndpoint.CalendarStep ∧ Primary
```

1. **`CalendarEndpoint.CalendarStep` (`Frozen.lean:169-177`, `TYPES.txt:4-17`)**:
   Defined as `Frozen.Accounting → CalendarEndpoint.PermutationNZ`, where `PermutationNZ` is:
   ```lean
   ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (H : Subgroup Gal(M/ℚ))
     (F : ℂ → ℂ), Differentiable ℂ F →
     (∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ artinLSeries_14 (1 : H →* ℂˣ) *
       Complex.exp (artinLSeries_6 (artinLSeries_3 H 1) s)) →
     ∀ s : ℂ, 1 / 2 < s.re → F s ≠ 0
   ```
   This matches item 1 of `CLAIM.md` clause for clause: assuming `Frozen.Accounting`, for every finite Galois number field `M / ℚ`, every subgroup `H ≤ Gal(M/ℚ)`, and every entire function `F : ℂ → ℂ` agreeing on `Re s > 1` with `(s - 1)^artinLSeries_14 (1 : H →* ℂˣ) * exp(artinLSeries_6 (artinLSeries_3 H 1) s)` (which equals `(s - 1) ζ_{M^H}(s)` on `Re s > 1`), `F s ≠ 0` for all `s` with `Re s > 1/2`.

2. **`Frozen.Primary` (`Frozen.lean:131-132`, `TYPES.txt:18-21`)**:
   Defined as `FiniteLaw ∧ PrimeBridge ∧ PoleProducts ∧ Accounting ∧ Expansion ∧ Selection ∧ Sign`, supplying both `Frozen.Accounting` (for `CalendarStep`) and the explicit-formula `Frozen.Sign` callback for `ZeroFreeHalfPlane.frobeniusWeight` (discharging `expEqPow_2`'s `hE` hypothesis in `Frozen.signAdapter : Primary → SignConsumer`, `Frozen.lean:148-157`).

### 2.2 `Frozen.Consumer` and `Frozen.adapter` (`Frozen.lean:268-273`, `TYPES.txt:22-30, 219-250`)
- `Frozen.Consumer` is the **unconditional** conjunction:
  ```lean
  ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf ∧
    RegularizedArtinGRH ∧ ArtinConjectureImpl
  ```
  There is no `hQ`, `[Places K]`, or other residual hypothesis on `Frozen.Consumer`:
  - `AllRegularizedZetaZeroFreeRightOfHalf`: for every number field `(K : Type) [Field K] [NumberField K]`, there exists `Z : ℂ → ℂ` holomorphic on `{s | 1/2 < s.re}`, equal to `(s - 1) * NumberField.dedekindZeta K s` on `1 < s.re`, and nonvanishing on `1/2 < s.re`.
  - `RegularizedArtinGRH`: for every relative Galois extension `L / K` of number fields, every finite-dimensional complex representation `ρ : Representation ℂ Gal(L/K) V`, and Euler factors `P v` satisfying `∀ v : HeightOneSpectrum (𝓞 K), IsEulerFactor ρ v (P v)`, there exists an entire `f : ℂ → ℂ` whose zeros in `{0 < s.re}` satisfy `s.re = 1/2` and for which `∏_v (P v (N(v)^{-s}))⁻¹` converges (`HasProd`) on `1 < s.re` to `f s / (s - 1) ^ Module.finrank ℂ ρ.invariants`.
  - `ArtinConjectureImpl`: for every Galois `L / K` and every nontrivial (`Nontrivial V`), irreducible (`∀ W, G-invariant → W = ⊥ ∨ W = ⊤`), non-identity (`∃ g, ρ g ≠ 1`) finite-dimensional complex representation `ρ`, local Euler factors exist at all finite places `v` and any family of Euler factors `P v` has Euler product converging on `1 < s.re` to an entire function `f : ℂ → ℂ`.
- `Frozen.adapter : Statement → Consumer` is proved without axioms/sorries via `⟨CalendarEndpoint.rightOfHalf (h.1 h.2.2.2.2.1), CalendarEndpoint.full h.2 h.1⟩`, combining `haveISubgroup` (Brauer induction package `ArtinLSeriesCondition_13`) and `DeductionImpl.mvPolynomialMatrix.{normBoundInProof_14, discrIdentity, infinitePlaceNormBound}` (Hecke L-function continuation inputs).

---

## 3. Required Additional Specification Checks

### 3.1 Required Check 1 — Genuineness of All Seven Conjuncts of `Frozen.Primary`

None of the seven conjuncts is `True`, a tautology, a vacuous implication, or a closed stand-in for the accounting argument. Each encodes an exact mathematical bridge or analytic step over the pinned `OAI` and `project-14` declarations:

1. **`FiniteLaw` (`Frozen.lean:43-47`)**: Equates `(if p ∈ clean M then (Common.frobLaw M p (j : ℤ)).expect f else 0)` with `∑ g : Gal(M/ℚ), ZeroFreeHalfPlane.frobeniusWeight M g p.val * f (g ^ j)`.
   - By `BSD.not_dvd_discr_iff_ramificationIdx` (`BSD/Discrim.lean:50`), `p ∈ clean M` (`∀ v, v.p = p → v.ramificationIdx ℚ = 1`) holds iff `¬ (p.val : ℤ) ∣ discr M`, matching the `if p.Prime ∧ ¬ (p : ℤ) ∣ discr M` guard of `frobeniusWeight` (`FrobeniusWeight.lean:51`).
   - Both libraries use **arithmetic** Frobenius (`BSD.FPlace.frobOver` = `arithFrobAt`, `FPlace/Relative.lean:41`, matching `IsArithFrobAt ℤ c P` in `frobeniusWeight`). At unramified primes, `frobDist_unram` collapses each fiber distribution to `Law.point (v.frobOver ℚ ^ j)`, yielding exact equality.

2. **`PrimeBridge` (`Frozen.lean:49-55`)**: For `0 < T`, `BVTest F`, and `supp(F g) ⊆ [0, T]`, equates `dg M * pSum M (cut M) F F` with `iicExp (ZeroFreeHalfPlane.frobeniusWeight M) 0 T 0 (expInProof_33 F)`.
   - On the LHS, `dg M = [M : ℚ] = |Gal(M/ℚ)|` cancels `(Nat.card Gal(M/ℚ))⁻¹` inside `corr` (`FourierDefs.lean:38`), giving `log p * exp(-(j log p)/2) * ∑_{c, τ} sh c p ∫_ℝ F τ x * F (c^j * τ) (x + j log p) dx`.
   - On the RHS (`Target.lean:22-28`), `expInProof_33 F τ w = exp(w/2) * F τ w` at `K0 = 0, δ = 0` produces `exp((u - j log p)/2) * exp(u/2) * exp(-u) = exp(-(j log p)/2)` independent of `u`; substituting `x = u - j log p` matches the LHS integrand and group index `c^j * τ` identically, while `supp(F) ⊆ [0, T]` restricts `u` to `[0, T]`, `p ≤ ⌊exp T⌋₊`, and `1 ≤ j ≤ ⌊T / log p⌋₊`.

3. **`PoleProducts` (`Frozen.lean:63-67`)**: For any windows `U, V : Window` and colors `a, b : Gal(M/ℚ)`, equates `(U.slot a).μ * (V.slot b).ell = U.amp * V.amp * growTerm U.θ V.θ (V.t - U.t)` and `(U.slot a).ell * (V.slot b).μ = U.amp * V.amp * decayTerm U.θ V.θ (V.t - U.t)`.
   - Unfolding `Window.band` (`[e^t(1 - θ), e^t(3/2 + θ)]`, `Window.lean:72`), `Slot.ell = m * log((3/2+θ)/(1-θ)) = amp * e^{t/2} * ell θ` and `Slot.μ = m * e^{-t} * (1/(1-θ) - 1/(3/2+θ)) = amp * e^{-t/2} * massD θ`, so both products hold identically.

4. **`Accounting` (`Frozen.lean:107-116`)**: Genuine open statement asserting, for every Galois `M` and `C : Calendar M`, both `Budget C (J (frobeniusWeight M))` (`bill ≤ (C.C + 22) * (1 + ∑_{t ∈ s} t * amplitude t (n t)^2)`) and the exact identity `bill C (J (frobeniusWeight M)) s n g = dg M * pSum M (cut M) (L.test U) (L.test U) - ∑_{t ∈ U} (L t).pole (L.rate U)` for all separated allowed plans `s, n, g` (`U = insert 0 s`).
   - By `Slot.prime_down` (`Slot.lean:206`), `pSum` vanishes on `i ≥ j`, leaving only `i < j` (`j - i ≥ 3`), where `γ^k * (L i).color = (L j).color ⟺ γ^k = (L j).color * ((L i).color)⁻¹`.
   - Off-diagonal pole pairs `(1 / dg M) ∑_{i ≠ j} (L i).μ (L j).ell` fold via `PoleProducts` and `dg M = |Gal(M/ℚ)|` to `∑_{i < j} amp_i amp_j (growTerm + decayTerm) / |G|`, matching `J`, while `Calendar.bound` (`Calendar.lean:253`) supplies the `(C.C + 22)` upper bound. No closed stand-in is present.

5. **`Expansion` (`Frozen.lean:87-90`)**: Asserts `Uniform (J sh) D.aevalIdentity_4` for every finite group `G`, `PrimeCondition_3 sh`, and `D : MatrixInProof_3 sh`.
   - Shifting `U = unitBand u 1 1` and `V = unitBand v (1 + x) c` by `+1` places `supp(U) ⊂ (0, 2)` and `supp(V) ⊂ (x, x + 2) ⊂ [0, x + 2]` for `u, v ∈ [0, 1/100]` and `x ≥ 3`.
   - In `MatrixInProof_3.iicExpEqExp` (`IicExpEqExp.lean:93`), the residue at `s = 1` cancels `(growTerm + decayTerm)/|G|`, the critical-line integral vanishes as `O(1/x)` uniformly in `u, v ∈ [0, 1/100]`, and the Poisson limit (`δ → 0⁺`, `ExistsExpBoundAnalyticOrderNatAt.lean:18`) of `-1/(2π) * [D.conjIdentity V U + D.conjIdentity U V]` evaluates (using `D.hCoefEqStarRingEnd` and `finsuppIdentity_8 : D.aevalIdentity_4 (-γ) c = conj(D.aevalIdentity_4 γ c)`, `FinsuppIdentity.lean:74`) to `-∑_t D.aevalIdentity_4 t c * W u v t * e^{i t x}` (both at `t = 0` and on `{t, -t}` pairs), matching `+ ∑_{t ∈ S}` in `Uniform`.

6. **`Selection` (`Frozen.lean:118-123`)**: Asserts `Budget C K → Uniform K θ → (∑ c, θ 0 c) = 0 → ∀ γ : ℝ, StarRingEndCondition (θ γ)`.
   - Real-valuedness of `K` and `W 0 0 γ = |bandMellin 0 (1/2 + iγ)|^2 > 0` (`bandMellin_ne_zero`, `BandsTransform.lean:59`) force `θ (-γ) c = conj(θ γ c)`. Modulating separated dyadic calendar weights by the nonnegative Fejér/3-mode test `1 + Re(conj(φ(g)) e^{iγt})` (whose `0`-mode is constant in `g` and annihilated by `∑_c θ 0 c = 0`) produces leading `-c_0 (log N)^2 Re ∑_{σ, τ} θ γ σ φ(σ τ) conj(φ τ)` in `bill` versus `O(log N)` on the RHS of `Budget`, forcing `StarRingEndCondition (θ γ)`.

7. **`Sign` (`Frozen.lean:125-129`)**: Asserts `∀ M [Field M] [NumberField M] [IsGalois ℚ M] (D : MatrixInProof_3 (frobeniusWeight M)), (∑ σ, D.aevalIdentity_4 0 σ) = 0 → ∀ γ, StarRingEndCondition (D.aevalIdentity_4 γ)`, which follows directly by instantiating `Places.canonical M`, `Calendar.exists_calendar M`, `primeConditionPrimeDiscr M`, `Accounting`, `Expansion`, and `Selection`.

### 3.2 Required Check 2 — Conjunction Projection Verification

In Lean 4, `∧` (`And`) is right-associative, so:
- `Frozen.Primary` parses as:
  `FiniteLaw ∧ (PrimeBridge ∧ (PoleProducts ∧ (Accounting ∧ (Expansion ∧ (Selection ∧ Sign)))))`
- `Frozen.Statement` parses as:
  `CalendarEndpoint.CalendarStep ∧ Frozen.Primary`

Tracing projections explicitly:
- On `p : Frozen.Primary`:
  - `p.1 : FiniteLaw`
  - `p.2.1 : PrimeBridge`
  - `p.2.2.1 : PoleProducts`
  - **`p.2.2.2.1 : Frozen.Accounting`** — used in `CalendarEndpoint.full` (`step h.2.2.2.1`, `Frozen.lean:254`).
  - `p.2.2.2.2.1 : Expansion`
  - `p.2.2.2.2.2.1 : Selection`
  - **`p.2.2.2.2.2.2 : Frozen.Sign`** — used in `Frozen.signAdapter` (`have sign : Sign := h.2.2.2.2.2.2`, `Frozen.lean:150`).
- On `h : Frozen.Statement`:
  - `h.1 : CalendarEndpoint.CalendarStep` (`= Frozen.Accounting → CalendarEndpoint.PermutationNZ`)
  - `h.2 : Frozen.Primary`
  - **`h.2.2.2.2.1 = (h.2).2.2.2.1 : Frozen.Accounting`** — used in `Frozen.adapter` (`h.1 h.2.2.2.2.1`, `Frozen.lean:273`). Moreover, Lean's kernel statically enforces that `h.2.2.2.2.1` has type `Frozen.Accounting` because `h.1` has domain `Frozen.Accounting` and all seven conjuncts of `Primary` are distinct definitions.

---

## 4. Adversarial Attack Matrix

| Attack Vector | Audit Target | Finding |
| :--- | :--- | :--- |
| **Casts (`ℕ → ℤ → ℝ → ℂ`)** | `frobLaw M p (j : ℤ)`, `frobeniusWeight M g p.val`, `/ ↑(Fintype.card G)`, `↑(K c u v x)`, `↑(t * x) * I`, `(↑(Nat.card Gal(M/ℚ)))⁻¹`, `(↑(Ideal.absNorm v.asIdeal)) ^ (-s)` | **Clean.** Every integer/natural quantity is coerced into `ℝ` or `ℂ` *before* division, subtraction, negation, or complex exponentiation (`TYPES.txt:154, 183, 200, 232, 249`). |
| **Truncated subtraction & division** | All `-`, `/`, `⌊·⌋₊` in `Frozen.lean` and `Frozen.Consumer` | **Clean.** Zero `ℕ`-subtractions (`ℕ - ℕ`) and zero truncated `ℕ`/`ℤ` divisions exist in `Frozen.lean` or `Frozen.Consumer`. All divisions occur in `ℝ` or `ℂ` with strictly nonzero denominators (`1 - u ≥ 0.99`, `3/2 + u ≥ 1.5`, `Fintype.card G ≥ 1`, `1 + |t| ≥ 1`, `s - 1 ≠ 0` on `Re s > 1`). In `iicExp`, `⌊exp T⌋₊` and `⌊T / log p⌋₊` are exact support bounds since `j log p > T ⟹ u - j log p < 0 ∉ [0, T]`. |
| **Quantifier order & uniformity** | `Uniform`, `Budget`, `PermutationNZ`, `RegularizedArtinGRH`, `ArtinConjectureImpl` | **Clean.** In `Uniform`, `∃ S X` precedes `∀ c u v x`, making `(S, X)` uniform over `G`, `u, v ∈ [0, 1/100]`, and `x ≥ X`. In `Budget`, `C.C` and `C.T` are fixed on `C : Calendar M` outside `∀ s n g`, preventing `(C.C + 22)` from scaling with `|s|`. In `RegularizedArtinGRH` / `ArtinConjectureImpl`, `∃ f` is global outside `∀ s`. |
| **Implicit class assumptions & universes** | `[Places M]`, `[IsGalois ℚ M]`, `M K L V : Type` | **Clean.** `Places.nonempty M` is proved unconditionally for every `[Field M] [NumberField M]` (`BSD/Canonical.lean:15`), and `[Places M]` does not appear in `PermutationNZ`, `Sign`, or `Frozen.Consumer`. `Type` (`Type 0`) matches the pinned upstream declarations in `OAI` and `project-14`. `isAlgebraicIdentity K L` lifts arbitrary `K` and relative Galois `L/K` into Galois `M/ℚ`. |
| **Vacuous hypotheses** | `Calendar M`, `Allowed`/`Separate`, `MatrixInProof_3`, `Match H F`, `IsEulerFactor` | **Clean.** Inhabited respectively by `Calendar.exists_calendar M`, dyadic powers `2^k ∈ [t^3, 2e^{t/2}]` at `3`-separated times `≥ C.T`, `matrixPrimeDiscr` (with `∑_σ D.aevalIdentity_4 0 σ = 0` via `valueNeZero_270`), `normBoundInProof_25`, and `existsIsEulerFactor`. |
| **Unfolding & non-abelian conventions** | `artinLSeries_14`, `artinLSeries_3`, `artinLSeries_6`, `IsEulerFactor`, `bill` color ratio | **Clean.** `artinLSeries_14 (1 : H →* ℂˣ) = 1` for all `H` (reflecting Frobenius reciprocity `⟨Ind_H^G 1_H, 1_G⟩ = 1`, matching the simple pole of `ζ_{M^H}(s)` at `s = 1`). In `bill`, `(L j).color * ((L i).color)⁻¹` is exact for non-abelian `Gal(M/ℚ)` (`γ^k * c_i = c_j ⟺ γ^k = c_j * c_i⁻¹`). |
| **Consumer linkage** | `Frozen.adapter : Frozen.Statement → Frozen.Consumer` | **Clean.** Kernel-checked theorem in `Frozen.lean:271-273` (`TYPES.txt:30`) producing all three native targets with zero residual assumptions. |

---

## 5. Control and Custom Instance Verification

All analytic and numerical checks were executed cleanly under both `python3 -B` and `python3 -B -O` via `memcap.py --limit-mb 8000` at `nice -n 19` (`verify_spec.py`):

1. **Given Satisfier (`Frozen.satisfier`, `Frozen.lean:281-290`)**:
   - Kernel-checked theorem for every Galois `M` with `[Places M]` and `H ≤ Gal(M/ℚ)` proving `Nonempty (Calendar M) ∧ ∃ F, Match H F ∧ F 2 ≠ 0`, instantiated at `M = ℚ, H = ⊤`.
   - Here `F(s) = (s - 1) ζ(s)` is entire and satisfies `F(2) = (2 - 1) ζ(2) = π²/6 ≈ 1.644934 ≠ 0`.

2. **Given Excluded Case (`Frozen.excluded`, `Frozen.lean:292-297`)**:
   - Kernel-checked theorem proving `¬ Match H (fun _ => 0)` for all `M, H` (with example `M = ℚ, H = ⊤`).
   - Although `F ≡ 0` is entire and vanishes on `Re s > 1/2`, `Match H F` rejects it on `Re s > 1` (`F(2) = 0 ≠ π²/6` via `valueNeZero_401`), confirming the agreement hypothesis excludes spurious zero functions.

3. **Given Boundary Case (`Frozen.boundary`, `Frozen.lean:299-304`)**:
   - Kernel-checked theorem for `H = ⊤` proving `F (1/2) ≠ 0 ∧ ¬ ((1 : ℝ)/2 < ((1/2 : ℂ)).re)` (with rational example).
   - At `s = 1/2`, `s.re = 1/2` lies on the boundary of `{s | 1/2 < s.re}` (`¬(1/2 < 1/2)`) with `F(1/2) = -1/2 · ζ(1/2) ≈ 0.730177 ≠ 0`.
   - Furthermore, at the first critical-line zero `s₁ = 1/2 + 14.1347251417i`, `|F(s₁)| < 10⁻¹³` (`F(s₁) = 0`), and `¬(1/2 < s₁.re)` holds: had `PermutationNZ` used `1/2 ≤ s.re` instead of strict `1/2 < s.re`, `PermutationNZ` would be false.

4. **Custom Instances of Our Own**:
   - **Instance A — Quadratic field with non-top subgroup (`M = ℚ(i)`, `Gal(M/ℚ) ≅ C₂`, `H = ⊥`, fixed field `K = ℚ(i)`)**:
     `artinLSeries_14 (1 : ⊥ →* ℂˣ) = 1` and `artinLSeries_3 ⊥ 1 = 1 + χ_{-4}`, so `F(s) = (s - 1) ζ(s) L(s, χ_{-4})`. Testing across `Re s > 1`, the pole `s = 1 ∈ {Re s > 1/2}`, and the critical strip `(1/2, 1)` gives `F(2) = (π²/6) G ≈ 1.506703 ≠ 0`, `F(1) = L(1, χ_{-4}) = π/4 ≈ 0.785398 ≠ 0`, and `F(3/4) ≈ 0.629847 ≠ 0`. This confirms `(s - 1)^1` neither leaves a pole (as exponent `0` would, causing vacuity) nor introduces a spurious zero at `s = 1` (as exponent `[G : H] = 2` would, falsifying `PermutationNZ`).
   - **Instance B — Non-abelian Galois group (`M = ℚ(∛2, ζ₃)`, `Gal(M/ℚ) ≅ S₃` of order `6`, `H = {e, (0 1)}` of order `2`, fixed field `K = ℚ(∛2)`)**:
     Verified `artinLSeries_3 H 1` takes values `(3, 1, 0)` on `(e, transpositions, 3-cycles)` (`= 1 + ρ_std`, mean `1 = artinLSeries_14 1`), verified `PoleProducts` to `< 10⁻¹³`, and evaluated both sides of `Frozen.Accounting`'s exact identity on a 3-slot separated plan `U = {0, 3.5, 7.2}` with non-commuting colors `(e, (0 1), (1 2 0)) ∈ S₃` (`c₂ c₁⁻¹ = (2 1 0) ≠ (0 2 1) = c₁⁻¹ c₂`):
     - `bill C (J (frobeniusWeight M)) s n g = -0.638752988`
     - `dg M * pSum M (cut M) (L.test U) (L.test U) - ∑_{t ∈ U} (L t).pole (L.rate U) = -0.638752988`
     - Absolute discrepancy: `1.09 × 10⁻¹⁴` (machine precision), whereas reversing the group product to `((L i).color)⁻¹ * (L j).color` on non-central weights produces an `O(1)` error (`> 0.1`).
