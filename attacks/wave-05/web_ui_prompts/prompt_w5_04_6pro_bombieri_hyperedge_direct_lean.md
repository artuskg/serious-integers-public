# Stage-B Wave 5 · Slot `W5-04` (`GPT-6-Pro` `[lean-direct]` Tier-B: Two-Source Hyperedge `BombieriLangHeights ∧ BombieriLangConjecture → BombieriLangHypersurface` (`E08-Joint` / `B72`))

## 0. Sandbox, Specification Integrity & Safety Rules (MANDATORY)
1. **Direct Archive Compilation (`[lean-direct]`):** Extract the attached `statements_only.tar`, import the **unmodified** modules verbatim:
   ```lean
   import BombieriLangHeights
   import BombieriLangConjecture
   import BombieriLangHypersurface
   ```
   and **actually compile your Lean `4.34.1` file against unmodified `statements_only` inside your sandbox using Lean `4.34.1` + Mathlib** before finalizing!
   - **NEVER** modify `statements_only/*.lean`, re-declare `Statement`, reference `*.statement` (`sorry`), or use `sorry`, `admit`, or custom `axiom`.
   - **NEVER** invoke any GitHub connector, external repository action, or outbound write tool.
   - **NO `.zip` bundles!** Return ONLY individual downloadable files: `/mnt/data/DirectArrow_BombieriLang_Hyperedge.lean` (plus optional `.md` report).
2. **Gate-A Locked Target Signatures (MUST APPEAR VERBATIM AT TOP LEVEL & PASS `#print axioms` WITH ONLY STANDARD AXIOMS):**
   ```lean
   theorem bombieriLang_joint_implies_hypersurface :
       BombieriLangHeights.Statement →
       BombieriLangConjecture.Statement →
       BombieriLangHypersurface.Statement
   ```
   Also expose the cleanly factored intermediate theorems (for clear auditability):
   - `bombieriLangConjecture_implies_withForms : BombieriLangConjecture.Statement → BombieriLangHypersurface.WithForms`
   - `bombieriLangHeights_implies_generalOver : BombieriLangHeights.Statement → BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver (fun g => ack 19 (g + 6))`
   - `generalOver_implies_oneHypersurfaceOver : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver (fun g => ack 19 (g + 6)) → BombieriLangHypersurface.Arithmetic.ProjectiveHeights.OneHypersurfaceOver (fun g => ack 19 (g + 6))`
   - `sizedDataExist_unconditional : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist`

## 1. Audited Mathematical Blueprint (`B72` / `E08-Joint`)
Read `BombieriLangHeights.lean`, `BombieriLangConjecture.lean`, and `BombieriLangHypersurface.lean` from `statements_only.tar`.
1. **Namespace Transport:** Notice `Bounded`, `Exceptional`, `AlgOfSize`, `QuotOfSize`, `ProjVariety`, `wedgeD`, `PluriForm`, `IsRegularOn`, `HasTrdeg`, `IsDivisorial`, `IndependentRatios`, `IsGeneralType`, `indeterminateValues`, and `BigDivisorial` are defined identically across `BombieriLangConjecture` and `BombieriLangHypersurface` (and `BombieriLangHeights`). Build clean 1-to-1 structural transport lemmas first!
2. **Sub-arrow 1 (`BombieriLangConjecture.BombieriLangWith (ack 17 (· + 5))` → `BombieriLangHypersurface.WithForms`):**
   - Given `g, k, θ, V, b, hb, n, m, T, f` with `0 < n` and fixed `d, D : ℕ`, `BombieriLangWith` says every `F`-point `x` of `V` (`finrank ℚ F ≤ d`, `|discr F| ≤ D`) with `x b ≠ 0` satisfies EITHER `Exceptional (G g) (fun l => x (T l) / x b)` OR `logHeight x ≤ d * G (g + d) * (1 + Real.log D)`.
   - Multiply together:
     1. the coordinate `X b` (handles `x b = 0`),
     2. the finite product of homogenizations of all nonzero bounded `ℤ`-polynomials `H` of `Bounded (G g)` in `n` variables whose homogenization does not lie in `V.ideal` (handles the `Exceptional` branch), and
     3. a bounded-degree homogeneous `ℤ`-polynomial vanishing on all finitely many rational/number-field points `x` of bounded height `≤ d * G (g + d) * (1 + Real.log D)` over fields of degree `≤ d` and discriminant `≤ D` (via Northcott / Hermite–Minkowski — OR even simpler: a single linear form `c · x = 0` for each of the finitely many height-bounded points, multiplied together, showing the product degree and `ℓ₁`-norm stay strictly inside `2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d + 1) ^ 2 * (d * G (g + d) * (Nat.log 2 D + 2) + 1))`!).
   - Verify `Ψ` is homogeneous, bounded, and `map (Int.castRingHom k) Ψ ∉ V.ideal` (using primality `V.isPrime`!).
3. **Sub-arrow 2 (`BombieriLangHeights.ProjectiveHeights.General` → `GeneralOver (ack 19 (· + 6))`):**
   - Given `(g, k, θ, V, b, hb, n, T)` in `GeneralOver`, construct a `BombieriLangHeights.Site V.M` with `K := V.functionField`, `x := fun i => V.coord i / V.coord b` (normalizing `x b = 1`, swapping coordinate `0` and `b` if needed, which costs at most `+1` in `g`, turning `ack 19 (g + 5)` into `ack 19 (g + 6)`!), prove `X.Size (g + 1)`, `IsGeneralType ℚ X.K n`, and apply `BombieriLangHeights.ProjectiveHeights.General`!
4. **Sub-arrow 3 (`GeneralOver G` → `OneHypersurfaceOver G`):**
   - Identical finite-product-of-hypersurfaces construction as Sub-arrow 1 (with `logHeight x ≤ G (g + d) * (1 + Real.log D)` — note no extra factor `d` here!).
5. **Sub-arrow 4 (`SizedDataExist` unconditionally in ZFC):**
   - Given `[NumberField k]`, `V : ProjVariety k`, `n : ℕ`, `IsGeneralType k V.functionField n`:
     - Pick primitive element `θ : k` (`Field.exists_primitive_element ℚ k`, so `adjoin ℚ {θ} = ⊤`),
     - Pick `b` with `X b ∉ V.ideal` (`V.relevant`),
     - From `IsGeneralType`, extract `m`, `ω : Fin (n+1) → PluriForm`, and a transcendence basis `T : Fin n → Fin (V.M + 1)` among the coordinate ratios `w (some i)` (since `V.functionField` is generated over `k` by `{w (some i)}`, any transcendence basis can be extracted from a generating set!),
     - Express `ω i = f i • (tprod (wedgeD t))` using 1-dimensionality of `⋀^n Ω[K/k]` over `K` (from `IsTranscendenceBasis k t`),
     - Pick `g₀` large enough so `V.M + m ≤ g₀`, every `w o` is `AlgOfSize g₀ t (w o)`, and every `f i` is `QuotOfSize g₀ w (f i)`!

## 2. Verification Requirements
1. Compile `/mnt/data/DirectArrow_BombieriLang_Hyperedge.lean` against unmodified `statements_only` on Lean `4.34.1` with **exit `0`**, **0 errors**, **0 `sorryAx`**, and **0 custom axioms** via `#print axioms`.
2. Return `/mnt/data/DirectArrow_BombieriLang_Hyperedge.lean` (NO `.zip`!) plus exact compiler + `#print axioms` output.
