# November `grh-lean` deep source anatomy against the December statements

**Fable 5.2 (max) · research sub-agent · Stage-B Wave 7 · 10 December 2026.** Source: `lsernau/grh-lean`, readable edition `grh/`, pinned commit `72fead102f663d5c7a407964a13dc0cf9d977207`. This pass executes the Supporting Read table of the Wave 6 re-read ([table](../wave-06/alpoge_post_reread_fable.md#L295-L303)) and closes its blind spot B5 ([B5](../wave-06/alpoge_post_reread_fable.md#L270)) by reading the Lean source instead of directory names. The December side is `statements_only/statements_only/`.

**Evidence labels.** [read] a declaration or docstring read at the pinned commit, or a workspace file, and linked. [derived] proved or computed here from read facts; these arguments are by hand and are not kernel-checked. [recalled] a published fact quoted from memory and not re-verified in this pass. [inferred] a reading the evidence favours but does not force. [conjecture] open.

## 0. Verdicts and findings

| Row | Released object → predicted November counterpart | Verdict | Reason |
|---|---|---|---|
| 1 | `IsDisc`, leading coefficient `μ ^ ord f` → the "integral leading unit" of the CM theta formal parameter | **QUALIFIED** | November has three unit normalisations and one rescaling of exactly the shape `μ ^ ord`. The rescaling has a universal valuation fixed by the splitting type of `p`, at every prime. It is not a radius that measures the curve. On November's own curve December's `μ` is a unit at every finite place. [§3](#3-row-1--the-leading-coefficient) |
| 2 | Window `2g ≤ k ≤ 4g` → a generation range in `NormalGeneration.lean` | **REFUTED** | The only ranges are the degrees `r ^ j` of theta functions on PEL tori. The file lies 14 import edges below `star_inequality`, on the Theorem C side only, and builds Galois representations. It is outside the import closure of the lattice. [§4](#4-row-2--the-window-and-theta-normality) |
| 3 | Lattice of D2 → the lattice whose Gram determinant `star_inequality` bounds | **REFUTED** | That lattice is a space of algebraic automorphic forms on a definite unitary group whose integral structure is pulled back through chains of twisted theta lifts. It is not a pole-order or jet filtration at a point. One-point jets occur only inside the kernels of the lifts. [§2](#2-row-3--the-objects-inside-star_inequality) |
| 4 | One-leg objects → `Lib/PadicHodge/Kisin` as the local seed of item 6 | **REFUTED** as a seed; presence **CONFIRMED** | Breuil–Kisin-type modules over `S ⊂ A_inf` exist and carry a one-leg Frobenius structure. They have two consumers: crystallinity of limits of Galois representations, and a bounded loss above `ℓ` in a Selmer bound. Both are deformation and congruence steps inside Theorem C. [§5](#5-row-4--the-spine-below-fittwistsexist) |

The re-read lists what would refute Reading K: "November's lattice is not a pole-order filtration in a formal parameter" ([Reading K](../wave-06/alpoge_post_reread_fable.md#L123)). [read] That condition holds.

**Findings.**

1. [read] **The lattice is defined extrinsically.** The source says the target forms "have no evident integral structure, so a target form is called integral if its lifts are". Integrality of `y` at `ι ∣ ℓ` means integrality of `Θ_ϑ y` for every `m`-fold anticyclotomic twist `ϑ` of modulus prime to `ℓ`. [§2.2](#22-the-lattice)
2. [read] [derived] **The term `−m · rem` is forced divisibility set against archimedean size.** The lift of a short source form is divisible by `∏ p ^ gain_p` over the primes `p < x₁` that do not split in `K`. Dividing by that product turns the archimedean bound into `mainAmount − m · rem`. Theorem C gives the lower bound `d_T · mainAmount` by a product formula with one twist per prime. [§2.4](#24-where-the-negative-term-comes-from)
3. [read] **About a third of the tree serves Theorem C only.** Of the 791 modules below `star_inequality`, 228 (149,511 of 473,289 lines) are imported only through Theorem C: Selmer groups, first-order congruences, crystalline lifting, Galois representations, integral models. The carrier-free engine is 12 files and 4,074 lines, under 1%. [§6](#6-hard-fought-against-the-right-definition)
4. [derived] **The same curve separates the two normalisations.** For November's CM curve `y² + a₁xy = x³ + x` with base point `(0,0)`, `IsDisc 1` holds with `μ = 1` at every finite place. December's disc height of that curve has no finite part. November's inequality is a sum over finite primes. The archimedean radius in November is the Chowla–Selberg period `Ω`, and it cancels. [§3.4](#34-decembers-disc-on-novembers-curve)
5. [read] [derived] **November's Dirichlet series is the logarithmic derivative of a quotient.** The weights `Λ(n)(1 − χ_K(n))` on `n ≡ 1 mod q` give `∏_ψ L(s,ψ) / L(s,ψχ_K)`. Landau's lemma then excludes zeros of the numerator only where the denominator has none, and the source arranges that by choosing the prime `d` from a zero-density count. Nothing in the source produces a sign. The `A_5` series `D(s)` has the same quotient shape with no family to choose from, and its poles lie on the line where a half-plane argument is silent. [§7](#7-landau-11a1-and-the-a_5-series)
6. [read] **"Stepanov" names one lemma.** `stepanov_count` bounds zeros at the residue classes of a local ring against the degree of a polynomial. It sits in the root lemma for the elementary divisors of a Hecke operator, which feeds the index bound. The global scheme is credited to size against divisibility. [§6.3](#63-stepanov-in-the-source)
7. [read] **The divisibility lives on the primes that do not split in `K`.** `gain_p = 0` at every split prime, and `γ_p = 0` there. The Wave 7 prompt W7-04 places its Frobenius-lift test at split primes, where November's mechanism contributes nothing. [§9](#9-corrections-and-additions-for-the-wiki)

## 1. Provenance, scope and method

- [read] **Source.** I read the commit archive that GitHub serves for the pinned commit, extracted outside the workspace. The commit id recorded in the archive header equals `72fead102f663d5c7a407964a13dc0cf9d977207`. The workspace Git guard refused `git clone`, so the check `git rev-parse HEAD` was not run; the archive header replaces it. Every November link below is a permalink at that commit.
- [read] **Scope of the proof.** RH and GRH for Dirichlet `L`-functions, with the axioms `propext`, `Classical.choice`, `Quot.sound`; "The proof is based on Levent Alpöge's, with Claude"; "No mathematician has read it through, and no paper comes with it." [README 5–11](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/README.md#L5-L11) · [README 33–34](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/README.md#L33-L34) · [`Statements.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Statements.lean#L3-L16) · [`grh`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L237-L239)
- **Not built.** I did not run `lake build` (the README asks for Lean v4.35.0 and one to two hours). Every claim here concerns statements, docstrings and `import` lines as written. [README 22–29](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/README.md#L22-L29)
- [derived] **Counts.** The edition has 803 modules and 477,124 physical lines, of which 299,902 are neither blank nor comment. The README's "about 300,000 lines" matches the second figure. [README 15](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/README.md#L15) Dependency figures are closures of `import` lines. They bound logical dependence from above: a file can import more than its theorems use.
- **Read in full or at the cited ranges.** `New/Reduction` (main inequality, Theorems A and B, lattices, heights, prime sums, data, zeros); `New/Determinant/Twist`; heads and main statements in `New/UpperBound`, `New/Derivatives`, `New/OneLift`, `New/Congruences`, `New/Spanning/SecondMoment`; `Lib/CM/FormalGroup`; `Lib/Shimura/ThetaNormality`, `GoodReduction`, `ThetaModuli`, `Eigenspace`; `Lib/PadicHodge/Kisin` and `Limit`; `Lib/Analytic`. `GUIDE.md` was read in full. `grh-compact/` was not compared.
- [read] **A slip in the brief.** `logJacobian` is defined in `BombieriLangHeights.lean`, not in `VojtaConjecture.lean`. The latter has `wedge` and `truncatedCount`. [`logJacobian`](../../statements_only/statements_only/BombieriLangHeights.lean#L100) · [`wedge`](../../statements_only/statements_only/VojtaConjecture.lean#L134)

## 2. Row 3 · the objects inside `star_inequality`

### 2.1 The statement and its proof

[read] The file head states the scheme:

> One covolume, corrected by an index, is bounded from both sides. […] Theorems A and B give a family of `n ≤ dim` target forms, a bound `V` for the logarithm of the squared covolume of its lifts (`TwistedLattice.CovolumeLe`) and a bound `δ` for its index (`TwistedLattice.IndexLe`). Up to errors,
> `mainAmount ≤ (V + 2 δ) / dim ≤ mainAmount - (n / dim) m rem`,
> where the lower bound is Theorem C. The main amount cancels.

[`MainInequality.lean` 7–16](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L7-L16)

```lean
theorem star_inequality {P : Parameters} (D : Data P) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
```

[`star_inequality`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L82-L88) · [proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L89-L156)

[read] The proof has six steps.

| Step | Lines | Content |
|---|---|---|
| Theorem B | [91–94](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L91-L94) | a set `t` of translates in the finite group `D.chosenGL` with `#t · dim src ≤ 5 d_T log(1 + 2b²)` whose images span at least `(1 − 4/b²) d_T` dimensions |
| Theorem A (a) | [95–101](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L95-L101) | the source is spanned by integral forms `φ` with `‖Θ₁ (g 𝔭 φ)‖²_σ ≤ exp(mainAmount − m · rem + f a log⁴ b)` for all `g` and all `σ ∈ Aut ℂ` |
| Family | [104–112](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L104-L112) | a basis `y_1, …, y_n` of the span of those images, `n ≥ (1 − 4/b²) d_T` |
| Covolume | [115–119](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L115-L119) | Hadamard: `CovolumeLe y (n · logNormSq)` |
| Index | [121–129](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L121-L129) | Theorem A (b): `IndexLe y (d_T · 10 log(1 + 2b²) · f a log³ b)` |
| Theorem C and cancellation | [132–156](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L132-L156) | `d_T (mainAmount − 3 loss) ≤ n · logNormSq + 2 δ`; since `mainAmount + loss ≥ 0` and `n ≤ d_T`, the terms `d_T · mainAmount` cancel, and division by `n ≥ d_T / 2` ends the proof |

The four inputs, as stated:

```lean
theorem span_short_integralRamified_eq_top :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare s φ)).normSqAt σ ≤
        exp (D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4)} = ⊤

theorem indexLe_normalizedPoincare (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, ∃ s ∈ t, y i ∈ D.normalizedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (#t * finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit))

theorem enough_forms :
    0 < D.targetDim ∧
    ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ s ∈ t, (D.normalizedPoincare s).range)

theorem integral_forms_long {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ
```

[Theorem A (a)](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L242-L257) · [Theorem A (b)](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L370-L375) · [Theorem B](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L443-L453) · [Theorem C](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L208-L217)

### 2.2 The lattice

[read] The lattice is `D.targetLattice`, an instance of an abstract structure `TwistedLattice V T`: linear maps `Θ_ξ : V → Space ξ` into inner product spaces, in each a module of vectors integral at `ι`, a predicate "the twist `ξ` is allowed at the prime `l`", and coordinates for the trivial twist in which the inner product has a rational matrix. [`TwistedLattice`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L105-L134)

```lean
def targetLattice : TwistedLattice D.targetForms D.MFoldTwist where
  Space (ϑ : D.MFoldTwist) := (D.levelPlaces ϑ.toTameChar).LevelForm (lastResidueLevel ϑ.toTameChar)
    (lastLevelChar ϑ.toTameChar) D.columnsY (D.lastEntry D.m)
  lift := D.Θ
  IsAllowed (l : ℕ) (ϑ : D.MFoldTwist) := l.Coprime ϑ.normQ
  lattice (_ : D.MFoldTwist) (ι : PrimePadicIso) := integralForms ι.place
  …
  Coord := ValueIndex (lastResidueLevel (1 : D.MFoldTwist).toTameChar) D.columnsY
  coord := valueCoord
  gramMatrix := valueMetric (lastResidueLevel (1 : D.MFoldTwist).toTameChar) D.columnsY
```

[`targetLattice`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L56-L83)

[read] Four facts fix what kind of lattice this is.

- **Vector space.** `D.targetForms` are "the good forms on the space `Y_0`": automorphic forms on the unitary group of a definite hermitian space over the CM field `E = K(ζ)`, of principal level, in the image of an idempotent. [head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L4-L23) · [`mem_integralVectors_targetLattice`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L85-L93)
- **Integrality.** "The target forms `D.targetForms` have no evident integral structure, so a target form is called integral if its lifts are." Formally `y` is integral at `ι` if and only if `D.Θ ϑ y ∈ integralForms ι.place` for every `ϑ` with `ϑ.normQ` prime to `ι.prime`. The general definition is an infimum of preimages over all allowed twists. [`integralVectors`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L144-L148)
- **Covolume.** For every automorphism `σ` of `ℂ`, the Gram determinant of the conjugates `σ Θ₁ y_i` of the untwisted lifts, in a rational Gram matrix on the values at class representatives in the standard basis of the Weyl module. [`CovolumeLe`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L272-L276) · [`normSqAt_targetLattice`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L95-L104)
- **Index.** Numbers `δ_l ≥ 0` with `∑ δ_l log l ≤ δ` such that at each `ι ∣ l` one matrix over `𝒪_ι` carries the family into the integral vectors with loss `δ_l`. "The matrix does not depend on the twist." [`IndexLe`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L156-L164)

The volume against which both are compared is `Z(ξ) = det(Θ_ξ* Θ_ξ)`, the Gram determinant of the lift map itself. [`volume`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L351-L353) · [`volume_targetLattice`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L106-L109)

### 2.3 Rows, columns, jets and translates

- [read] **"Columns" and "rows" are not the columns and rows of the determinant.** `Objects/Columns.lean` sets up the `X`-side: the chains `X_0 → X_1 → ⋯ → X_m`, restriction to `Y_m` and the composite lift. A "column" there is a column of the Young diagram of the weight: `columnCount` is "The number of columns of height h < 𝗇_j at the infinite place τ in the weight on X_j […]. For h = 1 it is `D.a` at the places in `New.Data.aPlaces` and 0 elsewhere". `Objects/Rows.lean` sets up the `Y`-side: the spaces `Y_j` and `W_j` and the target parameter. `Size/ShortColumns.lean` defines the divisibility measures and proves that short forms span the ramified source forms. [`Columns.lean` head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Columns.lean#L9-L44) · [`Rows.lean` head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean#L6-L37) · [`ShortColumns.lean` head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean#L6-L45)
- [read] **Source and target.** Source forms live on `X₀` (rank `k`), target forms on `Y₀` (rank `r`). A normalised Poincaré series `𝔭 = c_B c_ss⁻¹ #Ḡ · e₀𝒫` maps the first to the second, and it is translated by `g ∈ Ḡ = D.chosenGL`. The vectors whose Gram determinant is bounded are the target forms `y_i = g 𝔭 φ` with `φ` a short integral ramified source form. [GUIDE 11](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L11) · [GUIDE 71](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L71) · [`ShortAndEnough.lean` head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L7-L27)
- [read] **Lifts.** Target forms go from `Y₀` by `m` theta lifts to `Y_m` (rank `r + mt`). Source forms also go by `m` lifts to `X_m` and restrict to `Y_m`. A seesaw identity equates the two routes up to one constant for all twists. [GUIDE 11](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L11) · [GUIDE 57](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L57)
- [read] **Jets.** A jet is "P(∂)F(0), a Taylor coefficient of a theta function". The derivative is taken at the origin, in the additive coordinates `z_(τ,i)` indexed by an infinite place `τ` of `E` and a coordinate `i`. The orders are prescribed by the weights: `a = x b` at the `a`-places (class `1` mod `q₀`), and the weight `κ(τ)` in each of about `k` further directions, with `κ = b` on the `b`-places (class `−1` mod `q₀`) and `a / x₁` elsewhere. In general `schurJet κ F` is the matrix of jets of `F` along the entries of a Schur matrix indexed by the fillings of the diagrams, so `a` columns of height one at a place are a derivative of order `a` there. [`Count.lean` 31–33](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Divisibility/Count.lean#L31-L33) [GUIDE 56](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L56) · [GUIDE 74](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L74) · [`aPlaces`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L237-L239) · [`PrimeSums.lean` head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean#L3-L26)
- [read] **Translates.** There are two kinds. The lift kernels are expanded "in translates of the vacuum", indexed by tuples of translations `D.Translations`; and few translates of the Poincaré map by `Ḡ` fill the target, by a second-moment argument. [GUIDE 73](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L73) · [GUIDE 58](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L58) · [`isSpread_of_second_moment`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/FewTranslates.lean#L314-L326)

[inferred] So the question "jets at one point or many translates" has the answer "both, in different places". The derivatives are all at one point, but they are of one prescribed order profile and they sit in the matrix coefficients of the lift. The lattice itself is a lattice of functions on a finite double coset space with values in a Weyl module.

### 2.4 Where the negative term comes from

[read] The archimedean size of a derivative of order `j`, and the divisibility it is guaranteed at the primes that do not split in `K = ℚ(√−d)`:

```lean
def jetSize (j : ℕ) : ℝ := log j.factorial + j * log (D.M / P.bigOmega D.towerExp)

def primeSum (y : ℝ) (σ : D.Φ) : ℝ :=
  ∑ ν ∈ Finset.Icc 1 D.a, lambdaKResidueClass P.d 1 ν * (y / ν - D.weight (D.placeOfInt (-ν) * σ))⁺

def directionAmount : ℝ := ∑ σ : D.Φ, (D.jetSize (D.weight σ) - D.primeSum (D.weight σ) σ)

def mainAmount : ℝ := D.m * D.k * D.directionAmount

def totalRemainder : ℝ := ∑ τ ∈ D.aPlaces, (D.primeSum D.a τ - D.mainPrimeSum)
```

[`jetSize`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L257-L259) · [`primeSum`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L248-L252) · [`directionAmount`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L261-L264) · [`mainAmount`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean#L59-L62) · [`totalRemainder`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean#L71-L73)

[read] The local form of the prime sum, and the divisibility asked of the chain at `p`:

```lean
def localPrimeSum (y : ℝ) (σ : D.Φ) : ℝ := piPrimeValuation P.d p *
  ∑' e : ℕ, if e ∈ positivePartnerExponents P.d p then
    (y / p ^ e - D.weight (D.placeOfInt (-p ^ e) * σ))⁺ else 0

def gain : ℝ := D.m * (∑ τ ∈ D.aPlaces, D.localPrimeSum p D.a τ + D.k * D.localPrimeSumTotal p)
```

The exponent set is "the odd numbers if p is inert, all e ≥ 1 if p = d, none if p splits", and `gain_eq_zero` records that the gain vanishes "if `p` splits in `K` […] or if `p ≥ x₁`". [`localPrimeSum`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean#L66-L74) · [`gain`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean#L80-L83) · [`gain_eq_zero`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/Estimates.lean#L90-L92)

[read] The size theorem bounds every conjugate of the composite lift by `exp(B + β)` with `β = h_main − m · rem + 2 ∑ gain_p log p + f a log³ b`. The forced divisibility is then divided out: `c_B = ∏ l ^ (−g_l)` over the non-split primes below `x₁` and the level `N`, and "The positive rational number `c_B` adds `2 log c_B`, and the gains cancel". [`weylNormSq_compositeLift_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean#L426-L442) · [`invGainFactor`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L91-L93) · [proof of A (a)](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L258-L286)

[derived] Unwinding the definitions shows what `β` is. The global and local prime sums are related by `s_fin(y, σ) = ∑_p 2 log p · s_p(y, σ)`: at an inert `p` one has `Λ_K(p^e) = 2 log p` for odd `e` and `0` for even `e`, with `v(π_p) = 1`; at `p = d` one has `Λ_K(p^e) = log p` and `v(π_p) = ½`. Primes `p ≥ x₁` contribute to neither side. So `2 ∑_p gain_p log p = m (∑_{τ ∈ Φ_a} s_fin(a, τ) + k ∑_τ s_fin(κ(τ), τ))`, and

`β = m k ∑_τ s_∞(κ(τ)) + m · #Φ_a · s_main + f a log³ b`,

a purely archimedean quantity. After division by `c_B`, up to the stated errors,

`log ‖normalised lift‖² ≤ mainAmount − m ∑_{τ ∈ Φ_a} (s_fin(a, τ) − s_main) = mainAmount − m · rem`.

The negative term is the guaranteed divisibility of the order-`a` jets at the `a`-places, measured against the expected value `s_main` that stands for their archimedean size. The head of the main file names the literature of that comparison: "Earlier bounds for sums over primes by size against divisibility". [literature](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L69-L75)

[read] [derived] **Why residue classes and the cut-off `x` appear.** In `primeSum` the weight is evaluated at the place `−ν σ`: the integer `ν` acts on the group `(ℤ/q₁)ˣ` of infinite places. For `τ ∈ Φ_a` the place `−ν τ` is a `b`-place only if `ν ≡ 1 mod q₀`, and there the summand is `a (1/ν − 1/x)⁺` because `b = a / x`. Elsewhere it is `a (1/ν − 1/x₁)⁺`. Summing gives `rem = a (#Φ_b (R_{q₀}(x) − R_{q₀}(x₁)) + #Φ_a R₁(x₁))`. [`totalRemainder_eq`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean#L175-L180) The coupling of a place with its partner `−p^e τ` is a statement about the theta function, quoted in [§3.1](#31-what-the-source-normalises).

[read] **What cancels besides the main amount.** "The constant `c₁ = (logDerivMean d 1 1).re`, between the period and the expected value `a (log (a / κ̄) + c₁)` of the prime sums", and the excess of the `m` lifts against `a log N`. [what cancels](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L40-L55) · [`jetSize_sub_mainPrimeSum_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean#L67-L76) · [`mul_jetSize_sub_mainPrimeSum_sub_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean#L97-L106)

### 2.5 The lower bound

[read] Theorem C is the abstract statement "a twist for each prime" applied to `targetLattice`.

```lean
theorem covolume_add_index_nonneg {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {c δ b_volume b_short b_denom : ℝ} (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    {γ : T → ℂ} (hγ_ne : ∀ ξ : T, γ ξ ≠ 0)
    (hz_int : ∀ (i : Fin n') (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short)
    (hγ : HeightLe b_denom fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹)
    (hZ : HeightLe b_volume fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) :
    0 ≤ c + 2 * δ + n' * (b_short + b_denom) + b_volume := by
```

[`covolume_add_index_nonneg`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L467-L488)

[read] The height is a family indexed by pairs `ι` of a prime and an isomorphism `ℂ ≃ ℚ̄_l`, with one multiplier `H` for all `ι`:

```lean
def HeightLe (c : ℝ) (y : PrimePadicIso → ℂ) : Prop :=
  ∃ (H : ℂ) (α : ℝ) (h : ℕ → ℝ), H ≠ 0 ∧ (∀ l : ℕ, 0 ≤ h l) ∧
    (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α) ∧
    (∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ ((ι.prime : ℕ) : ℝ) ^ h ι.prime) ∧
    ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, h l * log l ≤ c
```

"The multiplier H, and so the bound at infinity, does not depend on ι, while y ι may; so each prime may use its own twist." [`HeightLe`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean#L38-L48) · [literature note](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean#L18-L22)

[read] The negative volume term is the height of `Z(1) / Z(ξ_ι)`: at most `d (b + f a log⁴ b − mainAmount)`, assembled from `m` single lifts each of height at most `d k (log b · denominatorBudget − directionAmount)`. [`heightLe_chainDeterminant_one_div`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L174-L185) · [`heightLe_liftDeterminant_ratio`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean#L722-L732) The guide's gloss on the directions that pay for it: each "is charged the upper bound for its size less its guaranteed divisibility, and `D.heightLe_liftDeterminant_ratio` repays it". [GUIDE 74](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L74)

### 2.6 Where the carrying index and `LocalLoss` enter

- [read] **Carrying index.** Theorem A (b) charges `2 · errorUnit = 2 f a log³ b` per source dimension per translate. It rests on a local statement: at each `l` an `𝒪`-module `S` of source forms of colength dividing `l ^ j`, `j ≤ err_l · dim`, on which every composite lift for every twist of level prime to `l` has valuation at least `gain_l − err_l`. The error comes from the elementary divisors of a Hecke operator. [`exists_colengthDvd_gaugeLe_divisibilityError`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L61-L80) · [`elementary_divisors`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean#L1158-L1175) The index enters the main inequality twice, as `2 δ`. [errors table](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L57-L67)
- [read] **`LocalLoss`.** It does not appear in Theorems A or B or in the statement of the lattice. It enters inside Theorem C, through the denominators of projections to lifts: `defectBound l = 10⁶ (m/k)(natB · v_l(M) + crystallineLoss halfGap natB l)` is "the unit at `l` of the bound on the loss of a lift", and the sum over primes of the resulting denominator bounds must stay within `denominatorBudget = f a log³ b / (m k)`. [`crystallineLoss`, `defectBound`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/LocalLoss/Basic.lean#L114-L126) · [`denominatorBudget`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/FitTwists.lean#L149-L153) · [`IsDenominatorBound`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/FitTwists.lean#L194-L203)

### 2.7 Line-by-line comparison with December

[read] The December objects: [`IsPointedCurve`](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L45), [`IsDisc`](../../statements_only/statements_only/SharpMordellConjecture.lean#L47-L50), [`HeightLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L56-L60), [`PointHeightAt`](../../statements_only/statements_only/SharpMordellConjecture.lean#L62-L64), [`IsPluriform`](../../statements_only/statements_only/SharpMordellConjecture.lean#L88-L89), [`IsIntegralForm`](../../statements_only/statements_only/SharpMordellConjecture.lean#L91-L93), [`HasUnitMass`](../../statements_only/statements_only/SharpMordellConjecture.lean#L95-L97), [`FormsLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L99-L105), [`IsMarkedDisc`](../../statements_only/statements_only/SharpMordellConjecture.lean#L144-L147), [`logJacobian`](../../statements_only/statements_only/BombieriLangHeights.lean#L100).

| Aspect | November, `star_inequality` | December, `Arithmetic.MilnorWood` |
|---|---|---|
| Carrier | algebraic automorphic forms on a definite unitary group over `E = K(ζ)`; the CM curve enters through the theta kernels of the lifts | a pointed curve as a subalgebra `A ⊂ F⸨X⸩` with `g` gaps |
| Vector space | `D.targetForms`, of dimension `d_T` | `A` by pole order; only the orders `2g … 4g` are constrained |
| Finite integrality | extrinsic: `Θ_ϑ y` integral for every allowed twist | intrinsic: `v (f.coeff n) ≤ 1` for Laurent coefficients after a reparametrisation with leading coefficients scaled by `μ ^ ord` |
| Archimedean structure | norms of all `Aut ℂ`-conjugates of `Θ₁ y` in a rational Gram matrix | bounded Laurent coefficients at infinite `v` (`IsDisc`); mass at most `1` of an `m`-form (`HasUnitMass`) |
| Quantity bounded | covolume plus twice the index of a family spanning at least `(1 − 4/b²) d_T`, from above and from below | `−∑_v log ‖μ_v‖` (`HeightLe`) and `∑_v log ‖η_v(P)‖` (`FormsLe`), from above only |
| Derivatives | jets `P(∂)F(0)` of prescribed order of theta functions in additive coordinates, charged `s_∞(j) = log j! + j log(M/Ω)` | none in `IsDisc`; `LaurentSeries.derivative` builds the forms of `IsPluriform`; `u'/u` bounds them in `IsIntegralForm`; `logJacobian` is a determinant of logarithmic derivatives |
| One point or many | derivatives at the origin; kernels expanded in translates of the vacuum; few translates by `Ḡ` fill the target | one point; `IsMarkedDisc` adds integral evaluation at marked points |
| Frobenius | multiplication by `π_p` at the primes not split in `K`, congruent to the `q_p`-power map in the formal parameter; no gain at split primes | none in any definition |
| Twists | one anticyclotomic `m`-fold tame twist for each `ι : ℂ ≃ ℚ̄_ℓ` | none; `HeightLe` allows a finite extension `E/F` |
| Where primes enter | every non-split prime below `x₁`, each with its own gain | finitely many: the set of finite `v` with `v (ν v) ≠ 1` is finite in `HeightLe`; the bad places `S` and `discr F` are on the right |
| Output | `m · rem ≤ f a log⁵ b`, an upper bound for a prime-sum remainder | height `≤ (1 + ε)(∑_S log N w + log ‖discr F‖) + B` |

### 2.8 Verdict for Row 3

**REFUTED.** [read] The lattice whose Gram determinant `star_inequality` bounds is not a filtration of a ring of functions by pole order or by jets at a point. It has no pole orders, its finite integral structure is defined through lifts, and the determinant on the other side is that of the lift map.

[derived] There is also a structural reason why it could not be a complete one-point filtration. For a formal parameter `T = z + …` the matrix `(∂_z^i T^j (0))_{i,j<N}` is triangular with diagonal `i!`. Its determinant is `∏ i!` for every formal group. So the covolume of the full jet filtration at one point carries no information about the splitting of `p`. The prime sums arise only because jets of one prescribed high order are used, a graded piece selected by the automorphic weight.

What survives of the re-read's comparison is the shape recorded at D2: short vectors give an upper bound on a covolume by Hadamard's inequality. [read] That is literally step "Covolume" above. [D2](../wave-06/alpoge_post_reread_fable.md#L74-L78)

## 3. Row 1 · the leading coefficient

Question: does November normalise by `μ ^ ord f`, or by an integral leading unit of the same mathematical type as `IsDisc`?

### 3.1 What the source normalises

[read] **The curve and the parameter.** The CM curve is `y² + a₁ x y = x³ + x` with `x = ℘(z + t) − ℘(t)`, `y = (℘'(z + t) − a₁ x(z)) / 2`, where `t` is a point of order two and the lattice is scaled so that `℘''(t) = 2`. The ring `𝒪[[y]]` contains `x` and is stable under `d/dz`. The formal parameter `T` is the part of `y` in degrees `≡ 1 mod q − 1`. [`IntegralParameter.lean` head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/IntegralParameter.lean#L3-L32) · [`FrobeniusCongruence.lean` head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/FormalGroup/FrobeniusCongruence.lean#L3-L35) · [`formalParam`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/FormalParameter.lean#L96-L99)

```lean
structure IsSeriesGenerator (A : Subring ℂ_[p]⟦X⟧) (T : ℂ_[p]⟦X⟧) : Prop where
  constantCoeff_eq_zero : constantCoeff T = 0
  coeff_one : coeff 1 T = 1
  mem_iff (f : ℂ_[p]⟦X⟧) : f ∈ A ↔ ∃ g : (valRingCp p)⟦X⟧, f = subst T (seriesToCp g)

lemma coeff_one_formalParam : coeff 1 (C.formalParam : ℂ_[p]⟦X⟧) = 1 :=
```

[`IsSeriesGenerator`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/IntegralParameter.lean#L73-L81) · [`coeff_one_formalParam`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/FormalParameter.lean#L124-L125)

[read] **Complex multiplication on the parameter.** `T(π z) = g(T)` with `g = π z + b₁ z^q + …` integral and `b₁` a unit. "That `b₁` is a unit follows from the bound for the height of the formal group"; the source cites Lubin–Tate.

```lean
lemma exists_rescale_piPrime_formalParam_eq : ∃ g : (valRingCp p)⟦X⟧,
    rescale (ιₚ (piPrime d p)) C.formalParam = subst C.formalParam (seriesToCp g) ∧
    (∀ n : ℕ, coeff n g ≠ 0 → ∃ i : ℕ, n = 1 + i * (primeNorm d p - 1)) ∧
    coeff 1 g = piPrimeInt d ∧
    IsUnit (coeff (primeNorm d p) g) := by
```

[`exists_rescale_piPrime_formalParam_eq`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/FormalParameter.lean#L179-L189) · [literature note](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/FormalParameter.lean#L29-L34)

[read] **The rescaling.**

```lean
lemma exists_scaled_formalParam : ∃ (ϖ : ℂ_[p]) (Y : (valRingCp p)⟦X⟧),
    ‖ϖ‖ = (p : ℝ) ^ (-varpiValuation d p) ∧
    rescale ϖ C.formalParam = ϖ • seriesToCp Y ∧
    PowerSeries.C (piPrimeInt d) ∣ Y - Y ^ primeNorm d p - X ∧
    ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0 := by
```

Here `ρ_p = varpiValuation d p = v(π_p) / (q_p − 1)` is `1/(p − 1)`, `1/(p² − 1)`, `1/(2p − 2)` for `p` split, inert, ramified in `K`, and `γ_p = gammaPrime d p = 1/(p − 1) − ρ_p` is `0`, `p/(p² − 1)`, `1/(2p − 2)`. For every `g ∈ 𝒪[[y]]` the series `g(ϖ z)` is integral. [`exists_scaled_formalParam`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/FormalParameter.lean#L217-L228) · [`varpiValuation`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/PrimeNotation.lean#L97-L101) · [`gammaPrime`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/PrimeNotation.lean#L126-L129) · [`rescale_mem_range_seriesToCp`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/FormalParameter.lean#L271-L277)

[read] **The theta function.** At a prime that does not split in `K`:

```lean
lemma exists_rescale_theta_eq_pow_mul_one_add_smul (hp : chiK d p ≠ 1) :
    ∃ H : ℂ_[p]⟦X⟧, H ∈ C.integralSeriesRing ∧
      rescale (ιₚ (piPrime d p)) (taylorVia ιₚ C.θ) =
        taylorVia ιₚ C.θ ^ primeNorm d p * (1 + ιₚ (piPrime d p) • H) := by
```

and the normal form `θ(ϖ z) = W exp(c_ϖ Ξ)` with `W`, `Ξ` integral, `c_ϖ = ϖ^(p+1) / p`, `Ξ ≡ ∑_e ∑_j λ_{e j} (z^(p^e) z)^(p^j)` modulo `π_p`, and the clause `(chiK d p = -1 → ∀ e : ℕ, Odd e → IsUnit (l e 0))`. In several variables the exponent is a sum of couplings `Γ_e = ∑ z_(τ,i)^(p^e) · z_(τ',i)`, where `τ' = −p^e τ` is the partner place. [Frobenius congruence](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/FormalGroup/FrobeniusCongruence.lean#L221-L227) · [`exists_exponent_tsum`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/FormalGroup/Exponent.lean#L693-L709) · [`coupling`, `HasNormalForm`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Divisibility/NormalForm.lean#L36-L54)

[read] **The count.** "A linear substitution makes the couplings that matter in the degree of the jet divisible by `π_p`, so that the series becomes integral in that degree. Legendre's bound applies, and the chain rule gives the factor whose valuation is deducted. Each box gains about `γ_p`". The cited literature is Katz 1981, Chellali, Fujiwara, and Bannai–Kobayashi–Yasuda, "Radius of convergence of the p-adic sigma function". [`Count.lean` head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Divisibility/Count.lean#L20-L25) · [literature](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Divisibility/Count.lean#L48-L56)

[read] **At infinity.** A derivative of order `j` is charged `s_∞(j) = log j! + j log(M/Ω)`, with `Ω = exp(γ − Re L'/L(1, χ_K)) · 2π / rd_E`; the modulus of the scale is computed "from the area of the CM lattice and the formula of Chowla and Selberg". [`jetSize`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L257-L259) · [`bigOmega`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/FieldsAndPlaces.lean#L202-L204) · [`Scale.lean` head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/Scale.lean#L4-L33)

### 3.2 Three unit statements, none of them a radius

| Statement | Declaration | What it says |
|---|---|---|
| `coeff 1 T = 1` and `A = 𝒪[[T]]` | `IsSeriesGenerator`, `coeff_one_formalParam` | `T` is a parameter of the integral model with the same tangent vector as `z` and `y` |
| `IsUnit (coeff q g)` in `T(π z) = g(T)` | `exists_rescale_piPrime_formalParam_eq` | multiplication by `π_p` reduces to a unit multiple of the `q`-power map: the height bound of the formal group, a Lubin–Tate statement |
| `1 + π_p H`, and `IsUnit (l e 0)` for odd `e` at inert `p` | Frobenius congruence, `exists_exponent_tsum` | the congruence `θ(π_p z) ≡ θ(z)^(q_p)`, and that the divisibility count is attained |

[read] The wiki's phrase "`FrobeniusCongruence` uses the CM theta formal parameter and an integral leading unit" is accurate for the third row. [page 08, row A](../../wiki/pages/08-josebrox-repo-audit.md#pinned-audit-and-source-anatomy) The unit clause serves sharpness: "at an inert prime the theta product along the frame has a normal form with unit leading coefficients". [`Sharpness/Cases.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Sharpness/Cases.lean#L20-L21) [derived] None of the three is a free parameter. Each says that some coefficient has absolute value exactly `1`.

### 3.3 The one object of type `μ ^ ord`

[derived] `rescale ϖ` multiplies the coefficient of `zⁿ` by `ϖⁿ`. That is how `ι` acts on leading coefficients in `IsDisc`: `(ι f).leadingCoeff = μ ^ f.1.order * …`. So `ϖ` is the November object of the same formal type as `μ`: the functions integral in the formal parameter become integral in the additive coordinate after `z ↦ ϖ z`. It differs from December's `μ` in three ways.

1. **Its size is universal.** `‖ϖ‖ = p^(−ρ_p)` depends only on how `p` splits in `K`. It carries no information about the curve, the point or the field.
2. **It is non-trivial at every prime.** `ρ_p > 0` for all `p`, and `∑_p ρ_p log p` diverges. December's `HeightLe` requires the set of finite places with `v (ν v) ≠ 1` to be finite. The family `(ϖ_p)` is not an idèle and has no height.
3. **It is a linear substitution in the additive coordinate.** December's `ι` is an arbitrary algebra map. With the non-linear substitution `z ↦ T` the radius is `1` (next subsection).

[derived] What November uses is the difference `γ_p = 1/(p − 1) − ρ_p`. For `g ∈ 𝒪[[y]]`, integrality of `g(ϖ z)` gives `v(∂ⁿ g(0)) ≥ v(n!) − n ρ_p`, about `n γ_p`. Summed against `log p` over the non-split primes this is the prime sum `s_fin`, and the factorial is the term `log j!` of `s_∞`. So `γ_p` measures the gap between two coordinates at one point, the additive one and the formal one. It is positive exactly at the primes that do not split in `K`; [recalled] those are the primes of supersingular reduction (Deuring). This is an invariant of the formal group. It is not the size of a disc.

### 3.4 December's disc on November's curve

[derived] **Claim.** Let `F` contain `a₁`, let `P = (0,0)`, and let `A ⊂ F⸨X⸩` be the ring of functions regular away from `P`, expanded in `X = y`. Then `IsPointedCurve 1 A` holds, and at every finite place `IsDisc 1 v ι 1` holds with `ι` the inclusion.

*Proof.* `A = F[1/x, y/x²]`: the functions `1/x`, `y/x²`, `1/x²` have poles of order `2`, `3`, `4` at `P` and none elsewhere, the gap set is `{1}`, and the window `Set.Icc (2 * 1) (4 * 1)` is `{2, 3, 4}`. The equation gives `x (1 + x² − a₁ y) = y²`. [read] `x ∈ 𝒪[[y]]` and `‖a₁‖ ≤ 1`. [`IntegralParameter.lean` 18–24](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/IntegralParameter.lean#L18-L24) · [`norm_a₁_le_one`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/TorsionValues.lean#L63-L65) So `u = 1 + x² − a₁ y` is a unit of `𝒪[[y]]` with constant term `1`, and `1/x = y⁻² u`, `y/x² = y⁻³ u²`, `1/x² = y⁻⁴ u²` have leading coefficient `1` and coefficients in `𝒪`. ∎

[read] This holds at every prime, including `2` and `d`: the discriminant `a₁⁴ − 64` of the model has norm `1` under every ring homomorphism `ℂ → ℂ_[p]`. [`norm_disc_eq_one`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/GoodReduction.lean#L785-L793)

[derived] [recalled] **No larger radius is admissible.** Suppose `IsDisc 1 v ι μ` at a finite place. The monic bounded functions of orders `2` and `3` define an analytic map from the open unit disc to the curve with derivative `μ` at `0`. [recalled] An analytic map from a disc to a curve of positive genus with good reduction has image in one residue disc, because after a blow-up of the formal disc every component of the special fibre is rational and maps to a point. The residue disc of `P` is `‖y‖ < 1`, since `∂/∂x` of the equation is a unit at `P`. The non-archimedean Schwarz lemma then gives `‖μ‖ ≤ 1`.

[derived] So the disc height of the November curve at this point has no contribution from finite places. December's inequality for it concerns archimedean radii against `log ‖discr F‖`. November's inequality concerns a sum over finite primes that do not split. The two statements look at complementary sets of places of the same curve.

### 3.5 The archimedean side matches in type, and cancels

[read] The archimedean charge `log j! + j log(M/Ω)` has the form of a `j`-th derivative bounded by `j! · R^(−j)` with `R = Ω / M`. [inferred] At an infinite place a `μ` admissible in `IsDisc` for this curve is bounded by the scale of the period lattice, because bounded Laurent coefficients force the monic functions to converge on a punctured disc that avoids the other lattice points. So December's archimedean term for the November curve is of the type `log(1/Ω)`, the Chowla–Selberg period. [read] November does not estimate that constant. It cancels: "The constant `c₁` […], between the period and the expected value […] of the prime sums". [what cancels](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L46-L48)

### 3.6 Verdict for Row 1

**QUALIFIED.** The prediction named the wrong object and the right shape.

- [read] The "integral leading unit" exists in three forms. None is of the type of `μ`.
- [derived] The object of the type of `μ ^ ord` is `rescale ϖ`. Its valuation is a universal function of the splitting type, at every prime, and it enters only through `γ_p`.
- [derived] On November's own curve December's finite radii are all `1`. The one quantity in November that is a radius in December's sense, the period `Ω`, is the quantity November cancels.

The re-read's refutation clause for this row is "the normalisation is of another type". [inferred] It is met for the finite places and not met for the infinite ones.

## 4. Row 2 · the window and theta normality

### 4.1 What the files prove

[read] The statement called integral normal generation:

```lean
lemma normBall_pow_pow [IsFullRankLattice L₀] (hAH : IsAppellHumbert (L := L₀) B ζ)
    (hf_L₀ : f ∈ B.thetaSpace (L := L₀) ζ) (h_div : ∀ u : V, r • u ∈ L → u ∈ L₀) (j : ℕ) :
    G.normBall f ^ r ^ j = (G.pow j).normBall (f ^ r ^ j) := by
```

"the r^j-th power of the ball of radius ‖f‖ is the ball of radius ‖f^(r^j)‖ in degree r^j B […]; here r > 1, with v(r) = 1, is the level of `G`". The objects are theta functions for a full lattice `L` in a complex vector space with Appell–Humbert data, and `normBall` is the module of theta functions whose shifted values at all torsion points are bounded by `‖f‖`. [`normBall_pow_pow`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaNormality/NormalGeneration.lean#L518-L525) · [`normBall`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaNormality/NormalGeneration.lean#L303-L310) · [`normBall_pow`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaNormality/NormalGeneration.lean#L434-L445)

[read] Good reduction is analytic: `HasGoodReduction` extends ampleness by "Some natural N with v(N) = 1 maps the dual lattice of L into L. The level r > 1 has v(r) = 1. The sup norm is multiplicative". [`HasGoodReduction`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/GoodReduction/TorsionSizes.lean#L87-L98)

[read] The source states the range and the method: "Known result: Normal generation of sections on abelian varieties, kept under good reduction. Only degrees that are powers of one integer r are treated, over a rank-one valuation ring of the complex numbers […]. No cohomology or vanishing theorem is used." The citations are Koizumi 1976, Sekiguchi 1977 and Kempf 1988. [`RiemannRelation.lean` literature](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaNormality/RiemannRelation.lean#L38-L46)

[read] The application takes `r = D.paddedNorm` on PEL tori: the forms of degree `r^j` in the theta coordinates with integral coefficients are exactly the theta functions in the ball of `θ_c^(r^j)`. [`formSpan_eq_normBall`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaModuli/PELThetaTori.lean#L1063-L1074)

### 4.2 Where the files sit

- [read] **Importers of `Lib.Shimura.ThetaNormality.*`:** `Lib.General.Geometry.SerreTheorem`, `Lib.Shimura.ArcExtension`, `Lib.Shimura.ThetaModuli.FamilyFromPoints`, `Lib.Shimura.ThetaModuli.PELThetaTori`. No file of `New` imports them.
- [read] **Use.** `isCutOutAt_reduction` shows that the reductions of theta-null points are cut out by equations with the right ranks. It is used to build a family of abelian schemes over the closure of the theta-null points. That family gives an integral model "of Kuga–Sato type", and the model gives `exists_galois_rep`: a continuous `ℓ`-adic representation, unramified or crystalline at safe places, on which the Hecke polynomial kills Frobenius. [`isCutOutAt_reduction`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaNormality/RiemannRelation.lean#L614-L623) · [use in `UniversalFamily`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaModuli/UniversalFamily.lean#L187) · [use in `FamilyFromPoints`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaModuli/FamilyFromPoints.lean#L361) · [`Eigenspace.lean` overview](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/Eigenspace.lean#L20-L67) · [`exists_galois_rep`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/Eigenspace.lean#L682-L692) · [use in `SeedRepresentation`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/SeedRepresentation.lean#L542-L544)
- [derived] **Position in the import graph.** `NormalGeneration` and `RiemannRelation` are in the closure of Theorem C and in neither the closure of Theorems A and B nor that of `IntegralTargetForms`. The shortest import path from `MainInequality` has 14 edges: `LongForms → FitTwistsExist → FirstOrder.DenominatorBound → FirstOrder.TrianglePrimes → Lib.GaloisRep.TaylorWiles → Main.AllRanks → Lib.ClassField.Avatar.LocalGlobalCompatibility → Main.OddRank → Main.SplitCase → Main.SeedRepresentation → Lib.Shimura.ThetaModuli.UniversalFamily → Deformation.TangentBound → Lib.General.Geometry.SerreTheorem → NormalGeneration`.
- [read] The only `New` modules that import `Lib.Shimura` at all take `Uniformisation.HolomorphicFamilies` (for the spanning argument) and `HeckeTower.HeckeData`. [`FewTranslates.lean` imports](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/FewTranslates.lean#L1-L2)

### 4.3 Against the window

[read] December's window is `∀ k ∈ Set.Icc (2 * g) (4 * g)`, the pole orders at one point of a curve of genus `g` at which a monic bounded function is demanded. [`IsDisc`](../../statements_only/statements_only/SharpMordellConjecture.lean#L47-L50) In `Lib/Shimura/ThetaNormality` there is no curve, no point, no pole order and no genus; the word "genus" does not occur in `Lib/Shimura`. The range is the set of powers `r^j` of one integer that is a unit at the valuation.

[inferred] A resemblance of genre remains. Both statements say that an integral structure in high degree is generated multiplicatively from low degree under good reduction: `normBall f ^ r = normBall (f ^ r)` on one side, "products of the monic bounded functions are monic and bounded" on the other ([D2](../wave-06/alpoge_post_reread_fable.md#L74)). That is common to any integral projective normality statement and does not identify a counterpart.

### 4.4 Verdict for Row 2

**REFUTED.** [read] Theta normality plays no role in the lattice whose Gram determinant `star_inequality` bounds. It is a step in the construction of Galois representations for Theorem C. The window `[2g, 4g]` has no November counterpart. [inferred] It remains what the re-read's D2 says it is: the range of orders from which products generate all higher orders on a curve of genus `g`.

## 5. Row 4 · the spine below `FitTwistsExist`

### 5.1 The layers

[read] Theorem C needs a family of twists, one for each prime and each `ι`:

```lean
lemma New.exists_isRegularFamily {P : Parameters} (D : Data P) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ := by
```

`IsRegularFamily` asks for small ratios of Hecke `L`-values and for denominators of projections to lifts within `denominatorBudget`. The file "states the conclusion of the Selmer group argument". [`exists_isRegularFamily`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FitTwistsExist.lean#L514-L518) · [`IsRegularFamily`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/FitTwists.lean#L226-L231) · [`HasSmallRatios`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/FitTwists.lean#L214-L224) · [`FitTwistsExist.lean` head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FitTwistsExist.lean#L7-L43)

| Layer | Entry | Mathematical role, in the source's words |
|---|---|---|
| `New/OneLift` | [`heightLe_liftDeterminant_ratio`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean#L722-L732) | "The cost of one lift". "The product `Z_j (ϑ) det (pr U_ϑ)` depends on the twist `ϑ` only through Hecke values." [head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean#L4-L40) |
| `Congruences/FirstOrder` | [`DenominatorBound.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/DenominatorBound.lean#L7-L52) | "The bound that Ribet's method gives for the denominator of the orthogonal projection". "The bound counts local losses, class number, level, odd classes and congruences between the characters; the orders of the even classes, where Vandiver's conjecture lives, do not enter." |
| `Congruences/Selmer` | [`TwistingTheorem.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/TwistingTheorem.lean#L7-L41) | "one finite-order anticyclotomic twist ramified at new primes makes, for each of its first m powers, all Selmer groups short and the ratios of twisted to untwisted Hecke values barely divisible by ℓ. This limits congruences." |
| `Congruences/LocalLoss` | [`crystallineLoss`, `defectBound`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/LocalLoss/Basic.lean#L114-L126) | "the bound on the loss of a lift at the places of `E` above `ℓ`", through crystalline cocycles. [head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/LocalLoss/Basic.lean#L5-L50) |
| `Congruences/Lifting` | [`ExponentLattices.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Lifting/ExponentLattices.lean#L3-L54) | "The folder `New/Congruences/Lifting` is p-adic Hodge theory" ([GUIDE 54](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L54)): lattices with prescribed orders over a Kummer chart, and a depth lemma with a bounded step cost |
| `Lib/GaloisRep`, `Lib/Shimura`, `Lib/Cohomology`, `Lib/PadicComparison` | [`exists_galois_rep`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/Eigenspace.lean#L682-L692) | the crystalline Galois representations attached to the eigensystems of the lifts, cut out of the cohomology of an integral model |
| `Lib/PadicHodge/Kisin` | [`frame_theorem`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/FrameTheorem.lean#L731-L735) | "a substitute, in the form needed here, for part of Kisin's theorem on the module of a crystalline lattice" |

[read] The literature note of the entry file names the genre: "It is known that denominators of projections to lifts give Selmer classes and that twisting lowers Selmer ranks", with Prasanna (after Ribet and Wiles), Klosin and Mazur–Rubin as related work. [literature](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FitTwistsExist.lean#L34-L42)

### 5.2 What `Lib/PadicHodge/Kisin` contains

[read] "A chart (`New.Lift.Chart`) is a `Λ`-algebra map `Λ⟦X⟧ → A_inf`, with `Λ = W(𝔽_{p^f})`. It sends `X` to a non-unit Teichmüller lift `z = [ϖ^♭]`. It sends some `X^e V + p`, with `V` a unit, to a generator `E` of `ker θ`. `S` is its image." For a crystalline lattice the `S`-module `kisinModule` is free, `E^h φ N ⊆ N`, and its `A_inf`-span agrees with the lattice after inverting `τ`, "a case of the comparison over `A_inf[1/μ]` for Breuil–Kisin–Fargues modules (Bhatt–Morrow–Scholze 2018, Lemma 4.26)". The limits are stated: "The inclusion `E^n N ⊆ S φ N` and an equivalence of categories are not stated." [overview](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/FrameTheorem.lean#L16-L47) · [`free_kisinModule`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/FrameTheorem.lean#L831-L834) · [`saturateBy_tau_span_kisinModule`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/FrameTheorem.lean#L840-L845)

[recalled] A Breuil–Kisin–Fargues module is a shtuka with one leg over a perfectoid base. In that sense the re-read's fingerprint "One-leg objects were already in use in November" is **confirmed** by the source and no longer rests on directory names. [fingerprint](../wave-06/alpoge_post_reread_fable.md#L136)

### 5.3 Its two consumers

1. [read] **The loss above `ℓ` in the Selmer bound.** `ExponentLattices` is the only file that imports `FrameTheorem`. It studies elements of the Kisin module with prescribed orders at the primes `p_a = φ^a(E)`, and its depth lemma moves one step at a bounded cost. The chain upward is `ExponentLattices → HodgeExpansion → CupProductBound → TameCharts → CupOrthogonalityBounds → LocalLoss.CrystallineCocycles → LocalLoss.LocalLattices → Selmer.MainSummands → Selmer.TwistingTheorem → FitTwistsExist`. The cited purpose: "This bounds the loss above p in the Selmer bound." [`ExponentLattices.lean` line 1](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Lifting/ExponentLattices.lean#L1) · [`CupOrthogonalityBounds.lean` literature](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Lifting/CupOrthogonalityBounds.lean#L40-L59)
2. [read] **Crystallinity of limits.** `CrystallineLimit` imports `Kisin.PeriodMatrixFrame` to prove that a `p`-adic limit of crystalline representations with bounded jumps is crystalline, with a uniform bound for period denominators. The cited sources are Liu 2007 and Berger 2004. It feeds `local_clauses_of_trace_limit`, the local conditions for Galois representations obtained as limits of traces. [`CrystallineLimit.lean` head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Limit/CrystallineLimit.lean#L1-L22) · [`TraceLimit.lean` literature](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Limit/TraceLimit.lean#L70-L79)

[read] [inferred] At module level `PeriodMatrixFrame` is also below Theorems A and B, 7 import edges down, through `Lib.ClassField.Avatar.HeckeBaseChange`. That file holds the base change of characters of `U(1)`, which the columns use, together with a twisting lemma for Galois representations. I read this as co-location in one file. I did not trace it at the level of declarations. [`HeckeBaseChange.lean` head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean#L1-L23)

### 5.4 The different

The re-read asks whether the different appears as the unit of a derivative, with the Sen operator scaled by `E'(π)` ([fingerprint](../wave-06/alpoge_post_reread_fable.md#L137)). [read] The object is present, in a bounded role.

```lean
def KummerChart.differentBound : ℕ := if k.e = 1 then 0 else padicValNat p k.e + 1

lemma exists_derivative_dvd_p_pow :
    ∃ P : (WittFq k.f)[X],
      k.E ∣ aeval k.z P ∧ theta (aeval k.z P.derivative).val ∣ p ^ k.differentBound := by

def cost (a : ℕ) (n : ℤ) : ℕ := padicValInt p n + (k.differentBound + 3 * a)

lemma theta_sub_one_dvd_pow_mul_theta_zTau {g : k.subgroup} {ω : Ainf}
    (hz : toGp g.val • k.z.val = WittVector.teichmuller p epsTilt ^ p ^ a * k.z.val)
    (hω : k.E.val * ω = toGp g.val • k.E.val) :
    theta (ω - 1) ∣ p ^ (k.differentBound + a) * theta k.zTau := by
```

[`differentBound`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/KummerChartExistence.lean#L288-L289) · [`exists_derivative_dvd_p_pow`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean#L84-L91) · [`cost`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Lifting/ExponentLattices.lean#L70-L73) · [`theta_sub_one_dvd_pow_mul_theta_zTau`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Lifting/ExponentLattices.lean#L91-L98)

[read] `exists_derivative_dvd_p_pow` is headed "Bound for the different of a chart": `θ(P'(z))` divides `p^d` for a polynomial `P` with `E ∣ P(z)`. The proof of the second lemma applies "Taylor's formula at `z`" to it, to bound how a Galois element of the chart moves `E`. The result enters as the constant `d` in the step cost `c_a(n) = v_p(n) + d + 3a`. [proof comment](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Lifting/ExponentLattices.lean#L99-L101)

[inferred] So the `E'`-type object is consumed as a bounded cost per step of a depth induction. It is not a slope and it is not summed into a term of the shape `log ‖discr‖`. Sen theory appears only in "Relation to the literature" notes of three files in `New/Congruences/Lifting`. The source neither supports nor refutes the re-read's [recalled] statement about Hodge–Tate crystals. It shows only that November did not need the different with slope one.

### 5.5 Verdict for Row 4

**Presence CONFIRMED; role as "local seed of item 6" REFUTED.** [read] `Lib/PadicHodge/Kisin` is a partial Breuil–Kisin theory with a one-leg Frobenius structure. Its two consumers are a Selmer-group loss bound above `ℓ` and the crystallinity of limits of Galois representations. Both are deformation-theoretic and congruence-lifting steps, and both sit inside Theorem C. The re-read's refutation clause is "they serve only unrelated local bounds". [inferred] It is met as far as the source can show. [inferred] Lineage cannot be decided from this source: a later definition could have grown out of these files, but nothing in them points beyond the local bound they prove. The words "shtuka", "Habiro" and "condensed" do not occur in the tree; "prismatic" occurs in two literature citations. [citation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/RadiusLemma.lean#L32-L34)

## 6. "Hard-fought" against "the right definition"

### 6.1 The architecture by dependence

[derived] Counts are closures of `import` lines below `New.Reduction.MainInequality` (791 modules, 473,289 physical lines). "A and B" is the closure of `ShortAndEnough`; "C" is the closure of `LongForms`.

| Part | Modules | Lines | Share |
|---|---|---|---|
| Imported only on the Theorem C side | 228 | 149,511 | 31.6% |
| Imported only on the A and B side | 36 | 21,690 | 4.6% |
| Shared by both sides | 526 | 301,930 | 63.8% |
| `MainInequality` itself | 1 | 158 | |

The C-only part, by folder (modules / lines): `New.Congruences` 53 / 34,811; `Lib.Shimura` 36 / 24,152; `Lib.Cohomology` 25 / 16,307; `Lib.GaloisRep` 24 / 15,843; `New.OneLift` 19 / 14,020; `Lib.PadicComparison` 17 / 11,109; `New.Determinant` 9 / 6,850; `Lib.ClassField` 10 / 6,293; `Lib.PadicHodge` 6 / 4,618; `Lib.LocalGL` 6 / 4,059; `Lib.Cyclotomic` 4 / 3,299; the rest 19 / 8,150. Cutting the single import `LongForms → FitTwistsExist` removes 74 modules and 47,848 lines. The A-and-B-only part is almost entirely `New.UpperBound` (30 / 19,324): the seesaw, the sizes and the elementary divisors.

[inferred] **Carrier-specific scaffolding.** Everything that mentions the CM field, the unitary groups, the lifts or their Galois representations: the theta machinery of `Lib/Weil` and `New/Derivatives`, the spanning argument's automorphic input in `New/Spanning`, and the whole C-only part.

[read] **Reusable engine.** Twelve files, 4,074 lines, 0.9% of the tree, whose main statements do not depend on the carrier or concern only Dirichlet series.

| File | Lines | Statement | What it asks of a new carrier |
|---|---|---|---|
| [`TwistedLattice.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L467-L488), `Heights.lean`, `Colength.lean` | 516, 234, 264 | `covolume_add_index_nonneg` | injective lifts for every twist; a completion of the family to a basis by short vectors; an allowed twist at every `ι`; one carrying matrix per `ι` valid for all allowed twists; three height bounds, of which the volume ratio must be negative enough |
| [`MainInequality.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L82-L88) | 158 | `star_inequality` | Theorems A, B and C for the same main amount, and `mainAmount ≥ 0` |
| [`FewTranslates.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/FewTranslates.lean#L314-L326) | 551 | `isSpread_of_second_moment` | a finite unitary action, a commuting projection, a near-isometry and a Hilbert–Schmidt second moment |
| [`Landau.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/Landau.lean#L212-L220), `EntireLFunction.lean` | 261, 209 | `IsPolar.landau` | a one-sided bound and the sign of the residues at real points |
| [`Criterion.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/Criterion.lean#L31-L42), `PrimeError.lean`, `PrimeNumberTheorem.lean`, `QuadraticTwist.lean`, `OneSidedBound.lean` | 91, 445, 239, 837, 269 | the passage from `star_inequality` to `grh` | Dirichlet characters only |

### 6.2 What "hard-fought" plausibly names

- [read] The source states the definitional gap itself: the target forms "have no evident integral structure, so a target form is called integral if its lifts are". [head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L7-L8)
- [derived] The C-only part exists to compute the covolume of that extrinsically defined lattice. The computation needs twists at which the integral structure through `Θ_ϑ` is controlled (denominators of projections, hence Selmer groups and first-order congruences), the ratio `Z(1)/Z(ξ)` in terms of Hecke values (`OneLift`), and Galois representations on which to run Ribet's method (integral models, cohomology, `p`-adic comparison, Kisin modules).
- [inferred] This is the natural referent of "hard-fought". It confirms the re-read's inference and gives it a size: 228 modules and about 150,000 lines. [re-read §5](../wave-06/alpoge_post_reread_fable.md#L188)
- [conjecture] A "right definition" in the December sense would supply an integral structure that is intrinsic and whose covolume is immediate, so that Theorem C's lower bound is a formal consequence. The source cannot test this.

[inferred] **Re-weighting of the re-read's readings.** These weights are my judgment after this read and carry no more authority than that. Reading K as stated falls from 35% to about 5%, since its engine clause identified November's lattice with the filtered lattice of D2. A weaker reading K′ takes its place at about 30%: the abstract engine of §6.1 (a twisted lattice, a covolume bounded from both sides, one twist or one local choice per place under a product formula) is run on a new intrinsic lattice. D stays at about 30%, B at 10%, none of these at 25%. [readings](../wave-06/alpoge_post_reread_fable.md#L121-L126)

### 6.3 "Stepanov" in the source

[read] The word occurs in one file. `stepanov_count`: if a non-zero polynomial `Φ` is divisible by `(X − ι x)^E` for every `x` of a local ring `W` with `q` residue classes, then `E · q ≤ deg Φ`.

```lean
lemma stepanov_count {R W : Type} [CommRing R] [CommRing W] [IsLocalRing W] (ι : W →+* R)
    {Φ : R[X]} (E : ℕ) (hΦ : Φ ≠ 0) (h_zero : ∀ x : W, X ^ E ∣ taylor (ι x) Φ) :
    E * Nat.card (ResidueField W) ≤ Φ.natDegree := by
```

It serves the root lemma, which "compares the degree of an auxiliary binary form with its zeros at the q + 1 rational points of the projective line". The setting is a `FrobeniusCycle`: ring maps `ι_s : W → R` indexed by letters `s ∈ ℤ/N` with `ι_{s+1} ≡ ι_s^P mod p`. The root lemma bounds the elementary divisors of a Hecke operator, and those give the index error of Theorem A (b). [`stepanov_count`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/RootLemma.lean#L58-L63) · [`RootLemma.lean` head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/RootLemma.lean#L3-L53)

[read] The global scheme is credited differently. The main file cites Pritsker on the Gelfond–Schnirelman method, Granville–Stark, Bombieri's Séminaire Bourbaki talk and van Frankenhuijsen as "Earlier bounds for sums over primes by size against divisibility". The lattice file says "Size-versus-divisibility bounds for a determinant are known in the literature" and cites Bost and Laurent's interpolation determinants. The heights file cites Gaudron's adelic slopes. [main literature](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L69-L75) · [lattice literature](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L34-L38) · [heights literature](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean#L18-L22)

[inferred] So "via Stepanov" is fair for the genre and for one local lemma. The Frobenius that the lemma uses is a cycle of `p`-adic embeddings of the CM field, which is the same structure as the partner places `−p^e τ` of §3.1. It is a Frobenius on places of one global field, not on points of a curve over a finite field.

## 7. Landau, `11a1` and the `A_5` series

### 7.1 What the analytic end proves

[read] The remainder, its poles, and the criterion:

```lean
def lambdaKResidueClass (n : ℕ) : ℝ := residueClass (1 : ZMod q) n * (1 - chiK d n)

def primeRemainder [NeZero q] (x : ℝ) : ℝ :=
  lambdaKSum d q 0 x - lambdaKSum d q 1 x - x.log / φ q - re (logDerivMean d q 1)

lemma isPolar_primeRemainder (hd : d % 8 = 7) (h_cop : q.Coprime d) :
    IsPolar (fun v : ℝ ↦ primeRemainder d q (Real.exp v)) fun s : ℂ ↦
      (∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireL ψ) s - analyticOrderNatAt (entireL (quadTwist ψ d)) s : ℂ)) /
        φ q / (s * (1 - s)) := by

lemma IsPolar.landau {r : ℂ → ℂ} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re) (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ : β < ρ.re) :
    r ρ = 0 := by

theorem New.LFunction_ne_zero_of_primeRemainder_le {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ}
    (hd₀_mod : d₀ % 8 = 7) (hd₀_cop : d₀.Coprime q₀) {β : ℝ} (hβ : 1 / 2 < β)
    (h_bound : ∀ d : Primes, (d : ℕ) ≡ d₀ [MOD q₀] →
      ∀ᶠ x : ℝ in atTop, primeRemainder d q₀ x ≤ x ^ (β - 1))
    (ψ : DirichletCharacter ℂ q₀) {ρ : ℂ} (hρ_ne : ρ ≠ 1) (hρ_re : β < ρ.re) :
    ψ.LFunction ρ ≠ 0 := by
```

[`lambdaKResidueClass`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean#L43-L45) · [`primeRemainder`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean#L60-L66) · [`isPolar_primeRemainder`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean#L405-L418) · [`IsPolar`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/EntireLFunction.lean#L72-L85) · [`IsPolar.landau`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/Landau.lean#L212-L220) · [criterion](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/Criterion.lean#L31-L42)

[read] The criterion's proof begins: "Choose `d` with no twisted zero in `β ≤ re s`, `|im s| ≤ |im ρ|`. There the residue `r s` of the transform of the remainder (`IsPolar`) is `n(s) / (φ(q₀) s (1 - s))` […]. It is `≥ 0` at real `x > β`, so `0` at `ρ` by Landau's lemma." The choice of `d` is a zero-density count for quadratic twists, played against the divergence of `∑ log p / p` over a class. [proof comment](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/Criterion.lean#L43-L46) · [`exists_entireL_quadTwist_ne_zero`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/QuadraticTwist.lean#L789-L800) · [`QuadraticTwist.lean` head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/QuadraticTwist.lean#L4-L31)

[read] The bound itself, and the end:

```lean
lemma Data.primeRemainder_le {P : Parameters} (D : Data P) :
    primeRemainder P.d P.q₀ D.x ≤ P.q₀.totient * D.logB ^ 6 / D.m +
      |primeRemainder P.d P.q₀ D.x₁| + D.logB * |primeRemainder P.d 1 D.x₁| := by

theorem eventually_primeRemainder_le_rpow {q₀ : ℕ} [NeZero q₀] (hq₀ : 18480 ∣ q₀) {d : ℕ}
    [hd_prime : Fact d.Prime] (hd : d ≡ q₀ / 2 - 1 [MOD q₀]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainder d q₀ y ≤ y ^ (-1 / 2 + ε) := by

theorem grh : DirichletLNonvanishingRightOfHalf := by
```

[`Data.primeRemainder_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L27-L35) · [`eventually_primeRemainder_le_rpow`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L197-L202) · [`grh`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L237-L239)

Every conclusion is for an open half-plane: `hβ : 1 / 2 < β` and `hρ_re : β < ρ.re`. Nothing is stated about orders of vanishing on the line.

### 7.2 Direction, and the quotient

[derived] Write `ψ_λ(t) = ∑_{n ≤ t} λ(n)` and `Δ(t) = ψ_λ(t) − t/φ(q)`. Since `1/n − 1/x = ∫_n^x t⁻² dt`,

`∑_{n ≤ x} λ(n)(1/n − 1/x) = ∫_1^x ψ_λ(t) t⁻² dt`, hence `R_q(x) = −∫_x^∞ Δ(t) t⁻² dt`.

So `R_q(x) ≤ x^(−1/2+ε)` is two things at once. It is an **upper** bound for the `(1/n − 1/x)`-weighted count of non-split prime powers up to `x`. It is a **lower** bound for the tail average of the unweighted non-split surplus. The two agree because the constant `c_q` fixes the total.

[read] [derived] The Dirichlet series of `λ` is `s / (φ(q)(s − 1)) + G_q(s)` with `φ(q) G_q = (L_q^K)'/L_q^K − L_q'/L_q − 1`, where `L_q` and `L_q^K` are the products of the `L(s,ψ)` and of the `L(s,ψχ_K)`. So, up to the factor `1/φ(q)` and the contribution of the pole at `1`, the series is the logarithmic derivative of the **quotient** `L_q / L_q^K`, with sign reversed. [`logDerivMean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean#L52-L58) A zero of an untwisted `L(s,ψ)` at real `ρ₀ ∈ (β, 1)` contributes `+n(ρ₀) x^(ρ₀−1) / (φ(q) ρ₀ (1 − ρ₀))` to `R_q(x)`: a positive residue, which the upper bound excludes. A zero of a twisted `L(s,ψχ_K)` contributes with the opposite sign, and Landau's lemma is silent about it.

[derived] This is the re-read's rule ([which bound Landau needs](../wave-06/alpoge_post_reread_fable.md#L190)) in the case "lower bound on `Ψ`, so zeros are excluded wherever `L` has no poles", applied to an `L` that does have poles. November removes the poles by the choice of `d`. It consumes two inputs: holomorphy of the `L(s,ψ)`, which makes `n(s) ≥ 0`, and a zero-density estimate over a family. It produces no sign.

[derived] **A correction to the re-read.** Its gloss "an upper count of nonsplit primes serves as a lower count of split ones" ([§5](../wave-06/alpoge_post_reread_fable.md#L202)) holds only for the weighted partial sums. With `R_all` for the weight `Λ(n)` on the class and `R_sp` for `Λ(n)(1 + χ_K(n))`, one has `R_ns = 2 R_all − R_sp`. November's `R_ns ≤ x^(−1/2+ε)` is therefore `R_sp ≥ 2 R_all − x^(−1/2+ε)`. That is not the hypothesis `R_sp ≤ C x^(−1/2+ε)` of the split-prime criterion PL1–PL3, whose `L` is a product with no poles. The wiki already keeps the two apart. [page 08, row D](../../wiki/pages/08-josebrox-repo-audit.md#pinned-audit-and-source-anatomy) · [B07](../../wiki/pages/10-verified-building-blocks.md#b07-november-grh-engine-primitives)

### 7.3 Where the saving `√x` comes from

[read] `star_inequality` gives `m · rem ≤ f a log⁵ b`, and `rem = a (#Φ_b (R_{q₀}(x) − R_{q₀}(x₁)) + #Φ_a R₁(x₁))`. Division by `m a #Φ_b` gives `Data.primeRemainder_le`, in which the saving is `log⁶ b / m`. The number of lifts satisfies `m ∈ [√x, 2√x]`, and the remainders at the far cut-off `x₁` are handled by the prime number theorem. The guide: "the exponent comes from log⁶ b / m with log b ≤ 2x^ε". [`m_mem`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L113-L114) · [sizes](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Sizes.lean#L12-L25) · [GUIDE 127](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L127)

[derived] So the saving across primes is the number of lifts in one chain. All non-split primes below `x₁` act on one determinant. This is what the re-read's criterion "The count must be made on one object over ℤ" describes. [criterion](../wave-06/alpoge_post_reread_fable.md#L203) I did not determine which inequality between the scales prevents `m` from exceeding `2√x`.

### 7.4 The aggregate inequality for `11a1`

The target is `∑_{p ≤ X} a_p log p ≥ −C_ε X^(1+ε)`. [W7-05](web_ui_prompts/prompt_w7_05_6pro_a5_5a5b_fnfield_control_and_11a1_landau.md#L17-L20)

1. [derived] **The criterion transfers, and is simpler.** `L(E, s)` is entire by modularity, so the transform of the remainder has residues of one sign and no auxiliary twist is needed. `IsPolar.landau` applies as it stands once `IsPolar` is proved for that remainder. This agrees with the re-read's reduction.
2. [derived] **The source of the inequality does not transfer.** November's local functional is `gain_p`, built from `γ_p`. It vanishes at split primes. Of the reduction of the curve at `p` it sees only the height of the formal group, through `γ_p` and the exponent set `I_p`. On a curve without complex multiplication it would be non-zero only at supersingular primes; [recalled] for `p ≥ 5` those have `a_p = 0`, and by Honda their formal groups are of the inert CM type. So the functional is supported exactly where `a_p log p` contributes nothing, and it is blind to `a_p` at ordinary primes.
3. [inferred] **What a transfer would need.** A local functional at each good prime that depends on `a_p`, for instance through the unit root at ordinary primes, which amounts to a Frobenius structure at every prime. In November the dependence on the residue class of `p` has a specific origin: `p` permutes the infinite places of the abelian field `E = K(ζ)`, the weights differ from place to place, and the theta function couples a place with its partner. For `a_p` no finite permutation action of that kind is available.
4. [read] **The premise in W7-02 is wrong.** The tree contains no `L`-function of an elliptic curve and no `EllipticCurve`. The CM curve is the carrier of the theta kernels in a proof about Dirichlet `L`-functions. The CM endomorphism is used, as the Frobenius congruence of §3.1 shows, but not on "ζ(s) and CM elliptic curves". This upholds the re-read's objection. [W7-02](web_ui_prompts/prompt_w7_02_6pro_wall3_11a1_stepanov_and_totreal_a5.md#L19) · [objection](../wave-06/alpoge_post_reread_fable.md#L39)

### 7.5 The `A_5` series `D(s)`

[derived] On `A_5`, `χ₃ − χ₃' = √5 (1_{5A} − 1_{5B})`. So with `D(s)` as in [W7-05](web_ui_prompts/prompt_w7_05_6pro_a5_5a5b_fnfield_control_and_11a1_landau.md#L16),

`√5 · D(s) = −L'/L(s, χ₃) + L'/L(s, χ₃')`,

up to the Euler factors at ramified primes: the logarithmic derivative, with sign reversed, of the quotient `L(s,χ₃) / L(s,χ₃')`. It has the shape of November's series for the weights `Λ(n)(1 − χ_K(n))`. Two things that November relies on are missing.

- **No family.** November avoids the poles of its quotient by choosing `d` among infinitely many primes of a class, with a zero-density count. `χ₃'` is the Galois conjugate of `χ₃`: one fixed function.
- **The line.** Under the released ERH the singularities of `D(s)` lie on `re s = 1/2`, generally at non-real points. `IsPolar.landau` concludes for `β < ρ.re` from the sign at real points. The inequality needed, `|n₃(s₀) − n₃'(s₀)| ≤ ord_{s₀} L(s, ε)`, is a two-sided bound on residues at points of the line.

[read] Nothing in `Lib/Analytic` or `New/Reduction` concerns multiplicities on the line, and the tree has no Artin `L`-function beyond Dirichlet characters.

[conjecture] One thing does carry over in principle. The residue class enters November through the action of integers on the infinite places of an abelian CM field, with weights that depend on the place. Over a non-abelian CM field, Frobenius classes act on places in the same way, so a class function such as `1_{5A} − 1_{5B}` could be encoded by a choice of weights. If so the obstruction to an `A_5` analogue is the sign on the line and not the encoding. Nothing in the source tests this.

## 8. Statements of the Wave 6 re-read that this read settles

| Re-read statement | Status now | Basis |
|---|---|---|
| The November proof covers `ζ` and Dirichlet `L` only; Kisin modules, period rings, integral models, theta moduli, first-order congruences and Selmer groups lie beneath the named steps. [§0 item 5](../wave-06/alpoge_post_reread_fable.md#L28) | **Confirmed**, now with roles | §1, §5 |
| Objection to "November … already works for CM elliptic curves". [disputed row](../wave-06/alpoge_post_reread_fable.md#L39) | **Upheld** | §7.4 |
| "The upper bound in November's `ShortColumns` step has this shape." [D2](../wave-06/alpoge_post_reread_fable.md#L78) | **Confirmed** for the shape: short vectors, Hadamard, covolume | §2.1 |
| "[conjecture] That the lattices coincide." [§4](../wave-06/alpoge_post_reread_fable.md#L155) | **Refuted** | §2.8 |
| One-leg objects "Genuine", on directory names. [§3](../wave-06/alpoge_post_reread_fable.md#L136) | **Confirmed** as present; role limited to two local uses | §5.2, §5.3 |
| The different, the Sen operator and `E'(π)`. [§3](../wave-06/alpoge_post_reread_fable.md#L137) | **Not settled** as a statement about the literature. November has the object as a bounded step cost | §5.4 |
| On CM curves an endomorphism reduces to Frobenius. [§4 item 4](../wave-06/alpoge_post_reread_fable.md#L166) | **Confirmed** on the November side: `T(π z) = g(T)` with `b₁` a unit, `Y − Y^q ≡ z` | §3.1 |
| "[conjecture] … replaces the CM endomorphism acting on the curve by the substitution acting on the disc". [§4](../wave-06/alpoge_post_reread_fable.md#L168) | **Still conjecture**, without its motivation from the lattice. In November the endomorphism acts in the exponent of a theta function, through couplings of partner places | §3.1, §2.8 |
| "A layer the anatomy omits … what 'hard-fought' refers to". [§5](../wave-06/alpoge_post_reread_fable.md#L188) | Layer **confirmed** and measured; the referent stays [inferred] | §6 |
| Which one-sided bound Landau needs. [§5](../wave-06/alpoge_post_reread_fable.md#L190) | **Confirmed**; November is the case of a quotient, with poles removed by the choice of `d` | §7.2 |
| "an upper count of nonsplit primes serves as a lower count of split ones". [§5](../wave-06/alpoge_post_reread_fable.md#L202) | **Corrected**: true for weighted partial sums only; `R_ns = 2 R_all − R_sp` | §7.2 |
| "The count must be made on one object over ℤ." [§5](../wave-06/alpoge_post_reread_fable.md#L203) · [Test 2.2](../wave-06/alpoge_post_reread_fable.md#L286) | **Confirmed** as a description of November: the saving is `1/m` | §7.3 |
| Test 1.4: "the November argument on the lattice of D2 should bound the denominators". [Test 1.4](../wave-06/alpoge_post_reread_fable.md#L281) | **Premise fails**: November has no argument on that lattice | §2.8, §3.4 |
| What would refute Reading K. [readings](../wave-06/alpoge_post_reread_fable.md#L123) | **Met** | §2.8 |
| "For the November repository I read the README, the statements file and directory names." [limits](../wave-06/alpoge_post_reread_fable.md#L310) | **Superseded** by this pass | §1 |

## 9. Corrections and additions for the wiki

**Page 10, B07** ([entry](../../wiki/pages/10-verified-building-blocks.md#b07-november-grh-engine-primitives)).

- [read] The five November anchors resolve to the named declarations: `star_inequality`, `elementary_divisors`, `isSpread_of_second_moment`, `covolume_add_index_nonneg`, `IsPolar.landau`.
- Add anchors: [Theorem A (a)](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L242-L257), [A (b)](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L370-L375), [B](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L443-L453), [C](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L208-L217), [`targetLattice`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L56-L83), [`HeightLe`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean#L38-L48), [`isPolar_primeRemainder`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean#L405-L418), [criterion](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/Criterion.lean#L31-L42), [`Data.primeRemainder_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L27-L35), [`stepanov_count`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/RootLemma.lean#L58-L63).
- Add to the import boundary: integrality of the target is defined through the lifts (§2.2), and the carrying matrix of the index must not depend on the twist.

**Page 08, source anatomy** ([table](../../wiki/pages/08-josebrox-repo-audit.md#pinned-audit-and-source-anatomy), rows A, C and D).

- Row A is accurate as written. Add that the "integral leading unit" is not a radius: the three unit statements of §3.2, and `rescale ϖ` with the universal valuation `ρ_p`. Add the vocabulary of §2.3: a "column" is a column of the Young diagram of the weight, `Columns.lean` and `Rows.lean` are the set-up files of the `X`-side and the `Y`-side, and the vectors of the determinant are target forms.
- Row C names `FitTwistsExist` and `DenominatorBound` and nothing beneath. Add the layer table of §5.1 and the size of the C-only part.
- Row D is accurate. Add that the non-split series is the logarithmic derivative of a quotient, that the poles are removed by the choice of `d`, and that the saving is `1/m` with `m ∈ [√x, 2√x]`.
- Add a row: the lattice is `targetLattice`, extrinsic, and is not a pole-order or jet filtration.

**Page 00, executive synthesis** ([November precedent](../../wiki/pages/00-executive-synthesis.md#stage-b--the-construction-decision)). The paragraph is accurate. Add two clauses: the integral structure of the target is defined through twisted lifts, and the identification of November's lattice with the lattice of D2 is refuted.

**Page 09, open problems** ([queue](../../wiki/pages/09-open-problems-queue.md)).

- New item: the definitional gap. Find an intrinsic integral structure, on the November target or on its replacement, whose covolume is computable without Theorem C.
- Reformulate Test 1.4. On the CM curve the finite radii of `IsDisc` are `1` (§3.4), and the complete one-point jet determinant is `∏ i!` (§2.8). A meaningful test asks whether jets of one prescribed order on `(E, Q)` bound the denominators of the multiples of `Q`.
- Under [item 3](../../wiki/pages/09-open-problems-queue.md#priority-1--global-inputs-missing-from-both-branches), the Artin sign on the line: record that the formalised Landau lemma concludes only for `β < ρ.re`. A one-sided estimate of November's kind clears an open half-plane and says nothing about residues on the line. Record also that `D(s)` is a quotient with no family (§7.1, §7.5).
- Under [item 2](../../wiki/pages/09-open-problems-queue.md#priority-1--global-inputs-missing-from-both-branches), simultaneous prime legs: [inferred] in November every non-split prime below `x₁` acts on one determinant. Each gain is the automatic divisibility of a Taylor coefficient in the additive coordinate (§3.3), and `c_B` collects the gains (§2.4). No congruence is imposed prime by prime. I did not compare this with the `∑(p − 1)` width of that item.
- Record the filter for any `11a1` engine: its local functional must depend on `a_p` at ordinary primes (§7.4).

**Wave 7 prompts W7-01 and W7-04.** [read] Both quote the cancellation correctly: `C ≤ n(M − m R + L₀)` against `d_T(M − 3 L₀) ≤ C + 2δ`. [W7-01](web_ui_prompts/prompt_w7_01_6pro_wall1_star_ineq_isdisc_moving_quad.md#L10) · [W7-04](web_ui_prompts/prompt_w7_04_6pro_genus1_isdisc_wieferich_and_cm_lift.md#L30-L33) Four facts of this read qualify how they use it.

- `M` is `mainAmount`: a logarithmic size per vector, the archimedean size of the prescribed jets less their guaranteed divisibility (§2.4). The ambient rank is `d_T`. `L₀` is the error `f a log⁴ b`.
- The lower bound is Theorem C. It holds for a lattice whose integrality is defined through every allowed twist, with one carrying matrix for all twists (§2.2). Its proof is the C-only third of the tree (§6.1).
- W7-04 puts its Frobenius lift at the split primes `p ≡ 1 mod 4`. November's gain is zero at every split prime: `gain_eq_zero`, with `γ_p = 0` (§2.4, §3.1). Its divisibility comes only from the primes that do not split in `K`.
- The "CM Frobenius-lift Stepanov auxiliary lattice built from `A_{≤k}`" has no counterpart in the source (§2.8, §6.3).

**Brief.** `logJacobian` is in `BombieriLangHeights.lean` (§1).

## 10. Limits of this pass

- **No build.** Statements, docstrings and import lines only. Where a conclusion depends on the exact hypothesis I quote the statement and not the docstring.
- **Coverage.** I read the files cited here, at the cited ranges or in full, out of 803. Proof bodies were read only where linked.
- **Import closures** bound dependence from above. The one case I noticed where this matters is recorded in §5.3.
- **Hand derivations** are not kernel-checked: the unwinding of `β` in §2.4, the disc of §3.4, the partial summation and the residue signs of §7.2, the identity for `D(s)` in §7.5. The maximality claim of §3.4 rests on a recalled fact of rigid geometry. The identification of December's archimedean radius with the period in §3.5 is [inferred].
- **Not determined.** Why `m ≤ 2√x`. Whether December's definition descends from `Lib/PadicHodge/Kisin`. Whether the encoding of §7.5 works.
- **Not read.** `grh-compact/`, the upstream note cited in the README, and `INDEX.md` / `REFERENCES.md` of the readable edition.
- **Weights** in §6.2 are subjective.
- **Wiki links.** Canonical wiki pages are linked at their headings, and rows and items are named in the text. A curation pass was changing their line numbers while this report was finished.
