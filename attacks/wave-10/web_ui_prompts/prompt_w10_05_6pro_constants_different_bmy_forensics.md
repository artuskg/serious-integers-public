# Stage-B Wave 10 Campaign W10-05 (`6 Pro`, Pure Mathematics + Exact Python): Forensics of the Constant Ladder (`comparisonConstant` → `derivativeConstant` → `constantZero`, `((r+3)!)^160`), Single-Different Preservation, and the `rho` / `tau` / `κ` Profile of `BogomolovMiyaokaYau.lean`

## 0. Custody, Mode & Strict Pure-Mathematical Filter
- Attached archive: `statements_only.tar` (41 unmodified Lean `4.34.1` files; expected SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`). Verify the TAR SHA-256 first and read the exact definitions in `FueterPolyaConjecture.lean` (lines 48–81), `EffectiveFaltingsCosets.lean` (lines 328–384), `EffectiveSubspace.lean` (lines 50–68), `AbcInequalityRelative.lean` (lines 25–68), `AbcInequalityFields.lean` (lines 45–78) and `BogomolovMiyaokaYau.lean` (lines 129–327).
- **DO NOT spend time writing uncompiled Lean code in this run!** Deliver **deep pure mathematics + exact Python/SymPy computational tests** (exact integer/rational/number-field/p-adic calculations; interval arithmetic for real integrals). No `.lean` fence is required or expected.
- **No external network / tool bans:** NEVER run `lake`, `elan`, or `curl`; NEVER invoke external repo connectors; NEVER deliver `.zip` bundles.
- **Pure-Mathematical Filter Rule:** Only genuine mathematical constructions, rigorous proofs, exact counterexamples, and quantitative obstructions count. Never argue from human engineering timelines or library availability.
- **Status discipline:** every line of §1 was re-checked against the archive text or by exact computation before this prompt was written. Items marked **CANDIDATE** are hypotheses for you to prove or refute; they are not facts.

---

## 1. Pre-Flight Verified State

### 1.1 Where the constants live (corrects an earlier working assumption)
- The ladder is defined in `FueterPolyaConjecture.lean`: `constantSizeC` (line 48), `comparisonConstant` (line 54), `comparisonConstantDiagonal` (line 61), `auxiliaryConstant` (line 67), `constantM` (line 69), `constantC` (line 71), `constantH` (line 73), `derivativeConstant` (line 75), `constantZero` (line 81). The same ladder is repeated in `EffectiveFaltingsCosets.lean` (`comparisonConstant` at line 328, `constantZero` at line 355), where it feeds `cRel` (line 365), `baseBound` (line 373), `vojtaBound` (line 376) and `vojtaConst` (line 384).
- `EffectiveSubspace.lean` and `AbcInequalityRelative.lean` contain **no** `comparisonConstant`. Their explicit constants are `singleBound` (`EffectiveSubspace.lean` line 50) and the exponent `((r+3)!)^160 (n+2)^2` (`AbcInequalityRelative.lean` line 35).

```lean
def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)
def comparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100
def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k
def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)
def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))
def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstantTuple.constantSizeC k) + 1) * ConstantTuple.constantSizeC k
def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))
def constantZero : ℕ → ℕ := derivativeConstant ConstantFamily.comparisonConstantDiagonal auxiliaryConstant
-- EffectiveSubspace.lean, line 50
def singleBound (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))
```

### 1.2 Exact computed structure of the ladder
- `comparisonConstant b n k = 100` whenever `b = 0`, `n = 0` or `k = 0`. At `(1,1,1)`: `E = 4000200`, `Ab = 48002428`, and the value has `2050` binary digits.
- For fixed `b, n ≥ 1` the `k`-degrees are: `E`: `2`; `Ab`: `2`; `H`: `16n²(b+2)`; `Y`: `16n²(b+2)+10`; the full constant: `32bn²(b+2)+20b+8`.
- On the diagonal `D(k) = comparisonConstant (k²) k k`: `log₂ D(k) = 75518.3, 1.07895·10⁶, 8.83988·10⁶, 4.93477·10⁷` for `k = 2, 3, 4, 5`.
- `constantZero 0 = 0`, and for every `k ≥ 1`: `T₆(1000k⁸+4) < constantZero k < T₆(1000k⁸+5)`, where `T₀(x) = x`, `T_{h+1}(x) = 2^{T_h(x)}` (kernel-verified in the campaign corpus). **CANDIDATE reading:** height `6 = 3 + 1 + 2`, with `3` from `constantSizeC`, `1` from the growth of `comparisonConstantDiagonal`, `2` from `auxiliaryConstant`.
- Abc exponents: `AbcRelativeFixedDegree` (`AbcInequalityRelative.lean` line 35) uses `C = 2^2^(((r+3)!)^160 (n+2)^2)` and `E = 2^(((r+3)!)^160 (n+2)^2)`. `SharpInequalityFixedDegree` (`AbcInequalityFields.lean` line 68) uses `2^2^(((d+3)!)^160 (n+2)^2)`; `SharpInequalityAllDegrees` (line 57) uses `2^2^2^(((d+3)!)^(80(d+1)) (n+2)^(d+1))`. With `Q = ((d+3)!)^80 (n+2)` the two exponents are `Q²` and `Q^{d+1}`; they coincide exactly at `d = 1`, while the tower heights differ (`2` versus `3`). `log₂(24^160 · 4) = 735.594…`.

### 1.3 Single-different facts
- Change of variable for divided-jet Wronskians: for `t = x^e` put `d = dt/dx = e x^{e-1}`. The Wronskian of `1, x, …, x^{n-1}` with respect to `t` equals `d^{-n(n-1)/2}` times the Wronskian with respect to `x`, which is `1`. This is the quadratic loss `n(n-1)/2`.
- `x = m√2`: minimal polynomial `T² − 2m²`, `disc = 8m²`, `[𝒪_K : ℤ[x]] = m`, field discriminant `8`; hence `log|disc ℤ[x]| − log|d_K| = 2 log m`.
- Campaign corpus: the first reading of the `log |discr K|` budget in `W6-06` was refuted in the kernel and replaced by a corrected budget (Gate B #11).

### 1.4 `BogomolovMiyaokaYau.lean`: exact profile
Verbatim archive text; the comment lines give the archive line numbers. `Node f P` (line 224) is the type of pairs (geometric point of `𝒳` over `P`, thickness `q.1.2 : ℕ`) subject to `IsThick` (line 222): étale-locally the model is `X₀X₁ = π^m` with `π ∈ P ∖ P²` (`IsNode`, line 213; `NodeRing`, line 211).
```lean
-- line 141
variable {E : Type} [Field E] (C : SmoothCurve E)
-- lines 162–164
def integral (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
    HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)}, ‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / m : ℝ) ∂(a • volume)
-- lines 166–167
def wedgeNorm (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, integral C a σ m s t (γ k) ^ (m / 2 : ℝ)
-- lines 185–187
def detDegree {E : Type} [Field E] [NumberField E] (C : SmoothCurve E) {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
    {i : C.X ⟶ 𝒳} {m n : ℕ} (a : ℝ≥0) (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field) (t : C.field) : ℝ :=
  Real.log (wedgeIndex (𝓞 E) ξ) - ∑ σ : E →+* ℂ, Real.log (wedgeNorm C a σ m s t).toReal
-- line 238
variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
-- line 240
abbrev Local : Type := (l.valuation F).valuationSubring
-- lines 242–243
def nu : ℕ∞ := ⨅ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local l))) (i : C.X ⟶ 𝒳) (_ : IsModel C f i),
  ENat.card (Node f (IsLocalRing.maximalIdeal _))
-- line 245
def rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)
-- lines 247–248
def tau : ℝ := sInf (insert (2 * C.genus - 2 : ℝ) {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local l)))
  (i : C.X ⟶ 𝒳), IsModel C f i ∧ r = rho C.genus (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ))})
-- lines 250–251
def nodeSum {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 F))) : ℝ := ∑ᶠ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
  ∑ᶠ q : Node f P.asIdeal, q.1.2 * Real.log (Ideal.absNorm P.asIdeal)
```
- `BoundsWith g d ε A` (line 280) quantifies over number fields `F ⊆ E` with `[F:ℚ] ≤ d`, curves `C` over `F` of genus `g`, a base change `C'` of `C` to `E`, every `f`, `i` with `IsStable C' f i`, and every pair of frames (`IsFrame`, line 174) `ξ₁, s₁, t₁` for `m = 1` and `ξ₂, s₂, t₂` for `m = 2`. It fixes `κ = detDegree C' 2 ξ₂ s₂ t₂ / [E:F] − detDegree C' 2 ξ₁ s₁ t₁ / [E:F]` (volume scale `a = 2` in both frames, `m = 2` minus `m = 1`), `δ = nodeSum f / [E:F]`, `Δ = log |discr F|`, `N l = log (absNorm l)`, and asserts finiteness of `{l | nu C l ≠ 0}` together with
  1. `κ ≤ (2g−2+ε)Δ + (1+ε) Σ_l min(2g−2, 3·nu C l)·N l + A`;
  2. `δ ≤ (4g+2+ε)(Δ + Σ_{nu ≠ 0} N l) + A`;
  3. `κ ≤ (2g−2+ε)Δ + Σ_{nu ≠ 0} (tau C l + ε)·N l + A`;
  4. `δ ≤ (4g+2+ε)Δ + Σ_{nu ≠ 0} ((2g+1)/(g−1)·tau C l + ε)·N l + A`.
- Numerals in the file: `3` occurs in `rho` (`3 * s`) and in `min (2g−2) (3 * nu)`; `1/2` occurs as the exponents `m / 2` (`wedgeNorm`, line 167), `2 / m` (`integral`, line 164) and as `n * m / 2 * Real.log a` (line 209, in `DegreeIdentities`, which starts at line 201). **The file contains no literal `1000`**; `A = 1000` is only the test value used by the corpus module `W9-03`. (A literal `1000` does occur in the ladder: `F (1000 * k ^ 8)` in `constantH`.)
- `RankEq` (line 271): ranks `g` for `m = 1` and `(2m−1)(g−1)` for `m ≥ 2`; so `n₁ = g`, `n₂ = 3g−3`, `2n₂ − n₁ = 5g − 6`.
- Verified identities: `rho` is `C¹` at `3s = g−1` (both one-sided slopes are `3`), `rho''` jumps from `0` to `−18/(g−1)`, `rho(g, g−1) = 5(g−1)/3`, `rho(2,1) = 5/3`, `lim_{s→∞} rho = 2g−2`; `(2g+1)/(g−1)·(2g−2) = 4g+2`; `12g/(4(g−1)) − 1 = (2g+1)/(g−1)`.
- Verified variational identity: `rho(g,s) = min_{0<u≤1} [(2g−2)(1−u) + 3su²]`, minimiser `u* = min(1, (g−1)/(3s))`. Restricting to `u = 1/e` with integer `e ≥ 1` reproduces `rho` at `(g,s) = (2,1)` (`e = 3`, value `5/3`) but gives `11/4 > 8/3 = rho(3,1)` at `(3,1)`. **CANDIDATE:** `u` is a reciprocal ramification index; the `(3,1)` gap shows that this cannot be the whole story.

### 1.5 The curve `277.a.277.1` (exact pre-flight checks)
- Model `y² + (x³+x²+x+1)y = −x² − x`; `D = h² + 4f = x⁶+2x⁵+3x⁴+4x³−x²−2x+1`; `disc(D) = 1134592 = 2¹²·277`; `D(−1) = 0`; `277 ≡ 1 (mod 3)`.
- `D ≡ (x−22)²(x+1)(x+123)(x²−78x+12) (mod 277)`. Affine singular point mod `277`: `(22, 101)` only; tangent-cone discriminant `≡ 153`, a non-residue (non-split node); `F(22,101) = 1137362 = 277·4106`; the `277`-adic critical value is `228·277 (mod 277²)`, so the thickness is `1`. Mod `2`: `F_y = (x+1)³`, `F_x = (x+1)²y + 1`, no singular point. Chart at infinity: `v² + (u³+u²+u+1)v + u⁵ + u⁴`, smooth along `u = 0` over every base.
- With `ν₂₇₇ = 1`, `s = 1`, `tau = min(2, rho(2,1)) = 5/3`, `Δ = 0`, `ε = 1`, `A = 1000` the four right-hand sides are `1022.4961`, `1061.8642`, `1014.9974`, `1052.4908` (`log 277 = 5.624018`).
- **CANDIDATE frames** `ω, xω` (`m = 1`) and `ω², xω², x²ω²` (`m = 2`), `ω = dx/(2y+h)`. For them `integral_m(c) = 4 ∫_ℂ |Σ_j c_j z^j|^{2/m} / |D(z)| dA(z)` at `a = 2`. Double-precision quadrature (two discretisations agreeing to `10⁻¹⁰`, not interval-certified): Gram entries `G₀₀ = 14.16284526`, `G₀₁ = −3.93443389`, `G₁₁ = 15.86532846`, `w₁ = √det G = 14.4643846`; `L¹` norms of `1, z, z²`: `14.1628453`, `12.6491559`, `15.8653285` (`log` of the product `7.9523486`); best frame found: `log ∏ = 7.5408853`. Rigorous lower bound `w₂ ≥ (2/7)³/6 = 4/1029` (from `|D| ≤ 14` on the unit disc, `∫_{|z|≤1} |p| dA ≥ (π/3)|c_k|` and the Leibniz bound). If `wedgeIndex = 1` for both frames, then `−4.8692 ≤ κ ≤ 8.2217` (numerical lower end, rigorous upper end given `w₁`). `W9-03` used only the envelope `κ < 220.69`.

---

## 2. Concrete Mathematical Tasks

### Task A — reverse-engineer the ladder (50% Core Engine)
1. **`comparisonConstant` before the diagonal restriction.** Find the elimination / derivative / jet-frame / zero-estimate theorem whose bookkeeping produces *exactly* `E`, `Ab`, `H`, `Y` and the final product. Account for every numeral and exponent: `100`, `10^4`, `b²`, `(2b)^b`, `(b+1)`, `4n`, `5 + (b+2)E + 2b`, `3^(25+b)`, `E^(b+2)`, `8n²`, `7n`, `E³`, `Ab²`, `Y^(2b)`, `+100`. For each one say whether it is forced by the argument or is slack, and identify the roles of `b`, `n`, `k`. Test every proposed derivation by an exact SymPy identity against the archive definition for all `1 ≤ b, n, k ≤ 4`.
2. **The diagonal `(k², k, k)`.** Explain which geometric quantities are specialised to `b = k²`, `n = k`, and why the result is then fed to `constantM` at `20k⁴` with the prefactor `2k`.
3. **The upper ladder.** Explain `constantSizeC`, `(F(S)+1)·S`, `10^4 k^8 (F(1000k^8)+1)` and the final square. Prove or refute the CANDIDATE `6 = 3 + 1 + 2` by exhibiting, for `k ≥ 1`, explicit towers bounding each stage.
4. **`((r+3)!)^160 (n+2)^2`.** Derive `(r+3)!`, the exponent `160 = 2·80`, and the relation between `Q²` (fixed degree, double exponential) and `Q^{d+1}` (all degrees, triple exponential). State the induction or reduction that converts one into the other.
5. **Single-different preservation.** Give concrete constructions in which the discriminant term has slope exactly `1` in `log |discr F|`, with no quadratic `n(n−1)/2` Wronskian loss: (a) for `x = m√2`, a frame that sees `d_K = 8` instead of `disc ℤ[x] = 8m²`, with the exact index bookkeeping for `m ≤ 50`; (b) for ramified `t = x^e`, a logarithmic or divided-power frame whose Wronskian exponent is linear in `n`. Tabulate exact different and discriminant exponents for `e ≤ 6`, `n ≤ 6`, and state precisely what remains lost (wild ramification included).

### Task B — the `rho` / `tau` / `κ` profile (BMY)
1. **Derive `rho`.** Identify the Arakelov-geometric inequality that yields the two branches, the breakpoint `3s = g−1`, the coefficient `3`, the saturation `2g−2`, and the weights `m/2`, `2/m`, `n·m/2·log a`. Explain `(2g+1)/(g−1)` and `4g+2` through the verified bookkeeping in §1.4. Decide the CANDIDATE variational interpretation, including the `(3,1)` gap.
2. **Analyse `tau`.** Prove which model realises the infimum of `∑ 1/thickness` (note: the infimum is over models of `C` over the local ring, with no base change in the definition), and compute `nu` and `tau` for `277.a.277.1` at every prime.
3. **Explicit `GlobalModel` candidate.** `GlobalModel` (line 300) asks for `C : SmoothCurve ℚ`, a scheme `𝒳`, `f : 𝒳 ⟶ Spec (𝓞 ℚ)` and `i : C.X ⟶ 𝒳` with `2 ≤ C.genus ∧ IsStable C f i`. Construct `𝒳`, `f` and `i` for `277.a.277.1`; prove the five fields of `IsModel` (line 146: `fibre`, `proper`, `flat`, `reduced`, `nodes`; the last one asks for an `IsChart`, line 135, around every point), compare them with the fibre condition of `FibreIdentities` (line 274), and then address the generator condition in `IsStable` (line 158). Separate what §1.5 already certifies from what is still missing.
4. **Arakelov metric and `κ`.** Prove or refute `wedgeIndex = 1` for the CANDIDATE frames (integrality and saturation at `2` and `277`), then give interval-certified enclosures of `w₁`, `w₂` and `κ` at `a = 2`, and the smallest `A` you can certify for the four inequalities with `F = E = ℚ`, `ε = 1`.

---

## 3. Deliverable Format
- Verify TAR SHA-256 first and confirm all 41 archive files remain unchanged.
- Present complete mathematical derivations, explicit Python-verified tables/certificates (reporting exact scripts/checks run), and clear `PROVED` / `COMPUTED` / `REFUTED` / `OPEN` verdicts for every sub-claim, including each CANDIDATE above. No uncompiled Lean file needed.
