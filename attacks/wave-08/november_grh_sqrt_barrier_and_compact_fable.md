# November `grh-lean`: the `√x` barrier, the compact edition and the documents

**Fable 5.2 (max) · research sub-agent · Stage-B Wave 8 · 10 December 2026.** Source: `lsernau/grh-lean`, both editions (`grh/` and `grh-compact/`), pinned commit `72fead102f663d5c7a407964a13dc0cf9d977207`. This pass settles the three items that the Wave 7 anatomy left open: which inequality keeps `m` from exceeding `2√x` ([§7.3](../wave-07/november_grh_deep_anatomy_fable.md#L571-L575)), and the unread `grh-compact/`, `INDEX.md`, `REFERENCES.md` and upstream note ([§10](../wave-07/november_grh_deep_anatomy_fable.md#L655-L664)).

**Evidence labels.** [read] a declaration, docstring, comment or document line read at the pinned commit and linked; "note" marks a statement of the upstream note, which lies outside the pin. [derived] obtained here by hand from read statements; not kernel-checked. [computed] the output of a search or a script over the extracted archive. [inferred] a reading that the evidence favours but does not force. [open] not determined.

## 0. Findings

1. [read] **`m ≤ 2√x` is a field of the data structure, not a consequence of other inequalities.** `New.Data` carries `m_mem : (m : ℝ) ∈ Icc (exp (logX / 2)) (2 * exp (logX / 2))`. The existence proof fills it with the least power of `2` that is at least `√x`. (§2.1)
2. [computed] **The upper half has one outlet.** `m_mem` occurs on five lines of the readable edition and two of the compact one. Its upper half reaches the proof only through one instance of the size calculus, `HasLogBound D u D.m (D.logX / 2 + (if u then 2 else 0))`, which records `m ≤ e²·√x`. Every step that needs `m` small is a call of `le_of_hasLogBound` or of one of its three variants. (§2.2)
3. [read] [derived] **Two comparisons are tight in `m`. Both lie inside Theorem C, in the cost of one lift, and both read `C·m² ≤ x·log² b`.** Theorem C gives each of the `m` lifts the budget `f a log⁴ b / m` per dimension, and two costs of one lift are proportional to `m`.
   - (B1), finite places: `4·10⁶·e¹⁸⁰·f·(m/k)·b·log b ≤ denominatorBudget = f a log³ b / (m k)`. The factor `m/k` is exact in `m`: of the `r` Hodge–Tate jumps of a main summand exactly `m` are low.
   - (B4), infinite places: `3·f·m·b·log² b ≤ f a log⁴ b / m`, up to lower terms. The factor `m` comes with the rank `12m + 1 − j` of the auxiliary definite space of the comparison operator.
   (§2.4)
4. [derived] **Two further ties in `m` come from rounded statements.** The multiplier bound `exp(f m b / k)` uses `m` as a majorant of a multiple of `log b`, and the exponent `m f b` of the level prime `N` is larger than what its proof gives by a factor of about `2k/x`. With the sizes that are proved, neither binds. (§2.5)
5. [derived] **Nothing else binds.** The next constraint is `1000·m⁹ ≤ k` in Theorem B, which allows `m` up to about `x^(5/9)`. The carrying index `2δ` does not involve `m`. The rank leakage is removed by a sign in the readable edition and by a crude bound with enormous slack in the compact one. (§2.6, §2.7)
6. [derived] **Past `√x` both tight comparisons fail together, and the edge is soft by a factor `log b`.** Both hold as long as `m ≤ √x · log b / C`. So `[√x, 2√x]` is a chosen interval that lies a factor of about `log b` inside the edge, and no comparison forces `m² ≤ C·x` with a fixed `C`. With `m = x^(1/2+η)` they need `C·x^(2η) ≤ log² b`, and the data only allow `log b ≤ x^(1/100)`. In the family that proves the theorem `log b ≈ x^ε`, so `η < ε` and the final exponent `−1/2 + O(ε)` does not move. The mechanism is a trade-off of the shape `R(x) ≲ polylog · (1/m + m/x)`, balanced at `m ≍ √x` up to powers of `log b`. (§2.8)
7. [derived] **Cross-check, conditional.** Under the repository's own theorem and its Landau lemma, a one-sided bound `R(x) ≤ x^(−1/2−η)` for all large `x` contradicts the classical zero count, provided the central residue has the sign `n(1/2) ≥ 0`. So some comparison had to tie at `m ≍ √x`; the sign condition is [open]. (§2.9)
8. [computed] [read] **`grh-compact/` is a second formal proof of the same five statements, not a compaction of the first.** 794 modules against 803, in a different folder layout, with 76,149 code lines against 299,902. `Statements.lean`, `Challenge.lean` and the build files are byte-identical. The scales, `m_mem`, the budget and the shape of Theorems A, B, C are the same. The data structure, the lattice layer, the treatment of the second cut-off and several constants differ. (§3)
9. [read] **The compact edition has no `TwistedLattice`, and its index is weaker.** There the carrying matrix of `IndexLe` may depend on the twist; only the loss is uniform in the twist. Wave 7 recorded twist-independence of the matrix as part of the import boundary; the compact Theorem C is proved without it. Integrality of a target form is still defined through its lifts. (§3.6)
10. [read] [computed] **The compact edition has the same two tight comparisons**, with the archimedean one stated directly against the budget, `≤ exp(r·B₀)`. (§3.9)
11. [read] **Documents.** The size-against-divisibility engine is credited to Pritsker, Granville–Stark, Bombieri and van Frankenhuijsen (prime sums), Bost and Laurent (determinants) and Gaudron and Bombieri–Gubler (heights). By the repository's own check, none of the four engine citations to Pritsker, Bost, Laurent and Gaudron has a confirmed place. `Lib/PadicHodge/Kisin` is described by its own heads as a substitute for part of Kisin's theorem, with existence only. No document in the archive states or suggests an extension beyond Dirichlet `L`-functions. (§4)
12. [read] **Upstream note.** It states the chain length `√X`, the timeline of the ingredients, and that the cost of one lift "would stop at 2/3 a priori" before twisting. It expects the Extended Riemann Hypothesis "with more time" and gives no argument. (§4.6)

## 1. Provenance, scope and method

- [computed] **Archive.** I read the commit archive that GitHub serves for the pinned commit: 10,972,158 bytes, SHA-256 `55b10ac94709eb3e00a3841b6c4e46c0ba6eefca9bda1f8f815f3b9630cfc3cd`. The commit id in the archive header equals the pin. It holds 1,627 files and no symbolic links: 818 under `grh/`, 807 under `grh-compact/`, and `LICENSE` and `README.md` at the root. It was extracted outside the workspace. There was no clone and no build.
- [read] **Upstream note.** The three READMEs and the compact guide cite `https://alpo.ge/remark.pdf`. It is not in the archive. I fetched it once on 10 December 2026: 245,114 bytes, SHA-256 `3fc97784b71ddd44ff8aa0a177e99622a1c61b13cfa843a0989ee4a7a0cfeb8d`, four pages, PDF creation date 20 November 2026. Its footnote 1 points to a Lean archive in fourteen parts, which I did not fetch.
- **Links.** Every link into `lsernau/grh-lean` is a permalink at the pinned commit. For the Markdown documents GitHub opens the rendered page; insert `?plain=1` before the fragment to see the cited lines. Links into this workspace are relative: reports and briefs at line ranges, wiki pages at headings.
- **Scope.** A read-only pass. This report is the only file written, and no existing file was edited.
- [computed] **Method for Part 1.** (i) Every occurrence of `m_mem`. (ii) Every call of the four comparison lemmas of the size calculus: 368 lines in 59 files of the readable edition, 237 lines in 56 files of the compact one. (iii) For each call that involves `m`, `ϱ`, `N` or a quantity defined through them, the exponents of both sides on the scales `log x`, `log x₁`, `log b`. (iv) For each tie, the statement that produces the smaller side. The coverage is in §2.10.

## 2. Part 1 · where `m ≤ 2√x` comes from

### 2.1 The field and its construction

[read] The bound is a field of the structure of admissible data, next to the two facts that make `m` a power of `2`:

```lean
  /-- `m` lies in `[√x, 2 √x]`. -/
  m_mem : (m : ℝ) ∈ Icc (exp (logX / 2)) (2 * exp (logX / 2))
  /-- `m` is a power of `2` with positive exponent, and `2 ^ s = m ^ 22`. -/
  exists_m_eq_two_pow : ∃ e : ℕ, m = 2 ^ (e + 1) ∧ towerExp = (e + 1) * 22
  /-- `s ≤ 32 log x`. -/
  towerExp_le : towerExp ≤ 32 * logX
```

[`m_mem`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L113-L114) · [`exists_m_eq_two_pow`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L117-L118) · [`towerExp_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L121-L122) · [structure and its docstring](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L71-L77)

[read] The docstring says: "The scales, `m` and `r` are not fixed: they lie in ranges, `m` and `r` are powers of `2` and `3`, and `q₁ x₁` divides `b`." The existence proof takes the least power of `2` above `√x`:

```lean
/-- The ranks at `x = exp y`, `y ≥ 2`. The least power `m` of `2` with `m ≥ √x` is at most `2 √x`,
and the least power `r` of `3` with `r ≥ x⁵` is at most `3 x⁵`. … -/
lemma exists_isLeast_two_pow_three_pow {y : ℝ} (hy : 2 ≤ y) :
    ∃ m r s : ℕ,
      IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ exp (y / 2) ≤ n} m ∧
      …
      m ≤ 2 * exp (y / 2) ∧
      … := by
  obtain ⟨a, hm, hm_pred_lt : ((2 : ℕ) : ℝ) ^ a < exp (y / 2)⟩ :=
    exists_isLeast_pow (z := exp (y / 2)) one_lt_two (by bound)
  …
  refine ⟨2 ^ (a + 1), 3 ^ (c + 1), (a + 1) * 22, hm, hr, by simpa [pow_succ'] using hm_pred_lt.le,
    …
```

[`exists_isLeast_two_pow_three_pow`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Existence.lean#L378-L399) · [the field is filled: `m_mem := ⟨hm_lower, hm_upper⟩`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Existence.lean#L785) · [`eventually_exists_data`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Existence.lean#L898)

[derived] So `m = 2^(a+1)` with `2^a < √x`: the factor `2` is the ratio of consecutive powers of `2`. No lemma of the tree deduces `m ≤ 2√x` from other constraints. The proof chooses `m` and then uses the bound.

[read] The lower half is what the construction needs. `mul_rank_lt_two_pow` proves `2 · l₀(s) · ((r + 1 − m) · 5r + 1) < 2 ^ s` from `√x ≤ m` and `2 ^ s = m ^ 22`, that is from `x¹¹ ≤ m²²`. [`mul_rank_lt_two_pow`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Existence.lean#L405) [inferred] This is the room that the sparse set of `b`-places with parameter `k t = (r + 1 − m) · 5r` needs in the tower of degree `2 ^ s`. [field `sparse`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L133-L134)

### 2.2 The single outlet

[computed] The word `m_mem` occurs on these lines and no others.

| edition | line | role |
|---|---|---|
| readable | [`AdmissibleData.lean` 114](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L113-L114) | the field |
| readable | [`Existence.lean` 785](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Existence.lean#L785) | the construction |
| readable | [`Magnitudes.lean` 421](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L419-L422) | the instance of the size calculus, both halves |
| readable | [`Sizes.lean` 71](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Sizes.lean#L69-L71) | `m_sq_mem_Icc : m² ∈ [x, 4x]`; the lemma is named nowhere else in the tree |
| readable | [`OneSidedBound.lean` 85](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L85) | the last step, lower half only: `(Set.mem_Icc.1 D.m_mem).1` |
| compact | [`Data/AdmissibleData.lean` 31](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L31) | the field |
| compact | [`Data/Magnitudes.lean` 131](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Magnitudes.lean#L131) | the instance |

[read] The outlet:

```lean
/-- The number `m` of lifts lies between `x^(1/2)` and `2 x^(1/2)`. -/
instance : HasLogBound D u D.m (D.logX / 2 + (if u then 2 else 0)) :=
  .of_mem_Icc (exp (D.logX / 2)) (2 * exp (D.logX / 2)) D.m_mem
    (by cases u <;> grind [D.scale_inequalities])
```

[read] `HasLogBound D u F l` means `|F| ≤ exp l` if `u` is true and `exp l ≤ F` otherwise. A comparison `F ≤ G` is proved by finding an upper exponent `l` of `F` and a lower exponent `l'` of `G` by instance search and letting `grind` decide `l < l'` from the five inequalities between the scales:

```lean
variable [D.HasLogUpper F l] [D.HasLogLower G l'] [D.HasLogUpper A l] [D.HasLogLower B l']
  (h_exp : l < l' := by
    clear_aux_decl
    clear * - D
    repeat clear ‹_›
    grind (splits := 99) [D.scale_inequalities])
…
protected lemma le_of_hasLogBound : F ≤ G := (D.lt_of_hasLogBound h_exp).le
```

[class `HasLogBound`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L44-L51) · [`scale_inequalities`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L74-L84) · [the four comparison lemmas](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L386-L411) · [guide: "Products add exponents. Sums take the maximum, plus 1 for an upper bound. … This is a linear problem in log x, log x₁, log b, log log b, log log x₁ and `P.constantBound`."](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L129)

[derived] So the calculus knows `½ log x ≤ log m ≤ ½ log x + 2`, and an upper bound on `m` can enter a proof only as the upper exponent `½ log x + 2` inside such a comparison.

### 2.3 Which comparisons can bind `m`

[read] The exponents that matter, with `c = P.constantBound`:

| quantity | lower exponent | upper exponent | instance |
|---|---|---|---|
| `m` | `½ log x` | `½ log x + 2` | [420](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L419-L422) |
| `r` | `5 log x` | `5 log x + 3` | [425](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L424-L427) |
| `k = r + 1 − m` | `5 log x − 2` | `5 log x + 3` | [448](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L447-L453) |
| `t = 5r` | `5 log x` | `5 log x + 8` | [456](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L455-L458) |
| `f`, the number of infinite places of `E` | `11 log x` | `11 log x + (log log b)/5 + c` | [488](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L485-L490) |
| `n_m = k + m(t + 1)` | `5.5 log x` | `5.5 log x + 12` | [498](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L497-L500) |
| level primes `p₀`, `p₁` | `10 log b` | `11 log b` | [503](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L502-L504) |

[read] The scales satisfy `10¹² c ≤ log log b`, `100 log log b ≤ log x`, `10⁶ log x ≤ log x₁`, `10⁶ log x₁ ≤ log b` and `6 log log x₁ ≤ log log b`. Further, `a = x b`, `errorUnit = f a log³ b` and `denominatorBudget = errorUnit / (m k)`. [`a`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L215) · [`errorUnit`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L255) · [`denominatorBudget`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/FitTwists.lean#L153)

[derived] Since `log b ≥ 10¹² log x`, a surplus power of `b` or of `x₁` on the larger side decides a comparison whatever `m` is, and among comparisons that tie in `b` and `x₁` a surplus power of `x` does. A comparison constrains `m` near `√x` only if the coefficients of `log b`, `log x₁` and `log x` on its two sides are equal and `m` has a higher degree on the smaller side. Then the decision falls to the coefficients of `log log b`. I found four such ties: two genuine (§2.4), two formal (§2.5).

### 2.4 The two binding comparisons

[read] **The budget of one lift.** Theorem C adds the heights of the `m` single lifts. Each ratio `Z_j(1) / Z_j(ξ_ι ^ j)` is given the height `d (f a log⁴ b / m − k · directionAmount)`, where `d = D.targetDim`; the identity behind it is `k · (log b · denominatorBudget) = f a log⁴ b / m`. The `m` bounds add up to `d (f a log⁴ b − mainAmount)` with `mainAmount = m k · directionAmount`. So of the error `3 f a log⁴ b` per dimension that Theorem C is allowed, the lifts receive `f a log⁴ b` in total and `f a log⁴ b / m` each. [single lifts and `h_budget`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L136-L151) · [sum over the lifts](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L174-L204) · [Theorem C](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L208-L217) · [errors per dimension](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L57-L67)

[read] Both tight comparisons feed the lemma that the index calls "The cost of one lift", `heightLe_liftDeterminant_ratio`: (B1) through `hθ.exists_denominator_bound j`, (B4) through `h_arch`. [lemma](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean#L722-L736) · [index row](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L64)

**(B1) Finite places: the denominators of the projection to lifts.**

```lean
lemma New.Selmer.sum_clearingBound_add_padicValNat_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, (clearingBound D l * log l +
      padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log l) ≤
        D.denominatorBudget := by
  …
    _ ≤ 4 * 10 ^ 6 * exp 180 * (D.f * ((D.m : ℝ) / D.k) * D.b * D.logB) +
        (1 + 2 * D.t) * D.x ^ 999 + D.x ^ 4000 + log D.chosenGroupOrder + D.x ^ 30 := by
        grw [sum_localDefectBound_mul_log_le D T hT,
          (isNegligible_twistError D).sum_mul_log_le T hT,
          (isNegligible_denominatorError D).sum_mul_log_le T hT,
          sum_padicValNat_mul_log_le T hT (a := D.chosenGroupOrder) le_rfl,
          (isNegligible_padicValNat_card_stdClasses D).sum_mul_log_le T hT]
    _ ≤ D.denominatorBudget := D.le_of_hasLogBound
```

[`sum_clearingBound_add_padicValNat_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FitTwistsExist.lean#L225-L236) · [the binding step](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FitTwistsExist.lean#L248-L255) · [its use for the regular family](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FitTwistsExist.lean#L534)

[read] The left side is a sum over primes `l`, with weights `log l`, of `clearingBound D l`, "the bound for the exponent of `l` in the denominator of a projection to lifts, per dimension and per unit of rank of the source", and of the `l`-adic valuation of a class number. Its main term comes from the local loss:

```lean
def crystallineLoss (h b l : ℕ) : ℕ :=
  padicValNat l
    ((2 * b).factorial * (∏ k ∈ Finset.Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), k) ^ h ^ 3)

def defectBound (l : ℕ) : NNReal :=
  10 ^ 6 * (D.m / D.k * (D.natB * padicValNat l D.M + crystallineLoss D.halfGap D.natB l))
```

[`crystallineLoss`, `defectBound`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/LocalLoss/Basic.lean#L114-L126) · [`localDefectBound = 4 f · defectBound`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/TraceRelations.lean#L99) · [`sum_defectBound_mul_log_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FitTwistsExist.lean#L102-L114) · [`sum_localDefectBound_mul_log_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FitTwistsExist.lean#L132-L143)

[read] **Why the loss carries `m/k`.** The Hodge–Tate jumps of the `j`-th descent pair at an embedding are `r` integers, and "exactly `m` of them have modulus at most `B`" for every `B` with `2mΔ ≤ B` and `B + t < w_j`. The condition `card_small_le` of a main summand records this as `#{small jumps} · k ≤ r · m`. The Tate dual then has few low jumps: "at most `⌊r m / k⌋` of its jumps at `γ` lie in `[-h₂² - 1, h₂² + 1]`". The defect of the dual of a lattice of rank `ρ` is bounded by `10⁵ (ρ ⌊2λ / (k t)⌋ m + ⌊ρ m / (k y)⌋ λ)`, with `λ = crystallineLoss` and an integer `0 < y ≤ t`, and `crystalline_bound_le_defectBound` bounds this by `ρ · defectBound / y`. [`countP_low_weights_descentPair`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/GaloisRepresentations/RowsFromEigensystems.lean#L117-L127) · [`isMainSummandWeights_descentPair`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/GaloisRepresentations/RowsFromEigensystems.lean#L143-L165) · [`card_small_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/LocalLoss/Basic.lean#L96-L97) · [`hasFewLowJumps_tateDual_of_isMainSummandWeights`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/LocalLoss/CrystallineDefect.lean#L416-L436) · [`crystalline_bound_le_defectBound`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/LocalLoss/CrystallineDefect.lean#L343-L356)

[derived] The number of low jumps is the number of lifts, `m = r + 1 − k`, so the degree `1` of the loss in `m` is not a rounding. Whether the charge per low jump, about `v_l((2b)!)`, is attained was not examined. [open]

[derived] In true sizes the comparison is `4·10⁶·e¹⁸⁰ · f · (m/k) · b · log b ≤ f · x b · log³ b / (m k)`, that is

`4·10⁶·e¹⁸⁰ · m² ≤ x · log² b`.

The other four terms on the left are powers of `x` and a logarithm; they are negligible against `b`.

[read] [derived] The constant is a rounding. `sum_localDefectBound_mul_log_le` bounds the bracket `b log M + log((2b)! · (b + 30h³)^(60h⁶))` of `sum_defectBound_mul_log_le` by `e¹⁸⁰ · b log b`. Its size is about `24 b log b`, from `log M ≤ 22 log b` and `log (2b)! ≈ 2b log b`. With that size the comparison reads about `10⁸ · m² ≤ x · log² b`.

**(B4) Infinite places: the size of the comparison determinant.**

```lean
  set A : ℝ := D.f * D.m * D.b * D.logB ^ 2
  …
  have h_arch (σ : ℂ ≃+* ℂ) : ‖σ (Δ 1)‖ ≤ exp (d * (3 * A)) := hU.norm_map_det_liftCompression_le σ
  have h_padic (ι : PrimePadicIso) :
      ‖ι.iso (Δ ((θ ι).powTwist j))‖ ≤ exp (d * (D.r * β ι.prime)) := …
  …
  · have h_bound : 3 * A + D.r * D.denominatorBudget +
      (10 * D.m * D.x₁ + D.k * (6 * D.denominatorBudget - D.directionAmount)) ≤
        D.k * (D.logB * D.denominatorBudget - D.directionAmount) := by
      simpa [A, mul_sub, add_sub] using D.le_of_hasLogBound
```

[`A`, `h_arch`, `h_padic`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean#L744-L753) · [`h_bound`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean#L762-L765)

[derived] The term `k · directionAmount` cancels, and `k · denominatorBudget = f a log³ b / m`. With `r = k + m − 1` what remains is `3 f m b log² b + 10 m x₁ ≤ (f a log³ b / m)(log b − 7 − (m − 1)/k)`, that is

`3 · m² ≤ x · log b · (log b − 7 − (m − 1)/k)`, up to the negligible term `10 m x₁`.

[read] **Why the size carries `m`.** The comparison operator passes through the definite space `W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m}` with `W♭ = E^{6m+1}`, of rank `12m + 1 − j`. The size lemma for its first factors has a degree `n ≤ (10 m + 1) q` and the factor `(M⁹)^((12 m + 1) q)`, where `q = #Φ · (b + a/x₁ + Δ + mΔ)` and `#Φ = f`:

```lean
lemma firstFactorSize_sq_le_exp {q n : ℕ} {H : ℤ}
    (hq : q = Fintype.card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap))
    (hn : n ≤ (10 * D.m + 1) * q) (hn_le_M : n ≤ D.M) (H_pos : 0 < H)
    (H_le : H ≤ (n ^ n) ^ 3) (φ : ℂ ≃+* ℂ) :
    … ≤ rexp (D.f * D.m * D.b * D.logB ^ 2)
```

[file head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/ComparisonOperator/FirstFactors.lean#L9-L11) · [`W♭`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/ComparisonOperator/FirstFactors.lean#L32) · [`firstFactorSize_sq_le_exp`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/ComparisonOperator/FirstFactors.lean#L150-L167) · [`h_scale` and the comment before it](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/ComparisonOperator/FirstFactors.lean#L168-L179)

```lean
  have h_scale :
      4 * log D.chosenGroupOrder +
        2 * (D.x ^ 30 + (D.x ^ 30 + (D.x₁ + D.x₁ +
          (D.x₁ + 2 * (2 * Core.numInfPlaces D.E * (2 * D.m + D.m) ^ 2) * log D.M +
            (n * 3 * 2 * log D.M / 2 + 9 * ((12 * D.m + 1) * q) * log D.M / 2))))) ≤
      D.f * D.m * D.b * D.logB ^ 2 := by
    grw [hn, hq]
    exact D.le_of_hasLogBound
```

[derived] The leading terms of `h_scale` are `6 n log M + 9 (12m + 1) q log M ≤ (168 m + 15) · q · log M`. With `q ≈ f b` and `20 log b ≤ log M ≤ 22 log b` this is between 3,360 and 3,696 times `m f b log b`. The term `72 f m² log M` has no factor `b` and is negligible. The stated bound `f m b log² b` exceeds the leading terms by the factor `log b / 3700` only, and its degree in `m` is the degree of the estimate that is proved.

[read] **How this size reaches the budget.** Write `A = f m b log² b`. The first factors are integral and small in the sense of `IsIntegralAndSmall`: "If `ϑ.Q` is empty, all conjugates of `y` have squared norm at most exp(f m b log² b)." The gluing map at the trivial twist multiplies squared norms by at most `exp (2A)`. The comparison operator `U_1` is "a multiple of the gluing map `glue j 1` after its adjoint", and `normSqAt_comparisonOp_le` bounds it by three factors `exp (2A)`: the gluing map twice and a count of frames. The result is the field `normSqAt_le` of `IsComparisonOperator`: "`U_1` multiplies norms at every `σ` by at most `exp (3 f m b log² b)`". `norm_map_det_liftCompression_le` turns it into `exp (3 d A)` for the determinant, which is `h_arch`. [`IsIntegralAndSmall`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/ComparisonOperator/FirstFactors.lean#L509-L520) · [`normSqAt_glue_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/ComparisonOperator/GluingMaps.lean#L751-L757) · [count of frames](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean#L443-L446) · [`normSqAt_comparisonOp_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean#L479-L488) · [field `normSqAt_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean#L192-L194) · [`norm_map_det_liftCompression_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean#L689-L699)

[derived] I sized the first factors only. I did not size the count of frames. The one further size comparison of `GluingMaps`, `h_size`, is not a tie in `log x`. [`h_size`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/ComparisonOperator/GluingMaps.lean#L692-L696)

**The two side by side.** [derived] Write `L = log x`, `B = log b`, `ℓ = log log b`.

| | (B1) finite places | (B4) infinite places |
|---|---|---|
| smaller side, main term | `4·10⁶·e¹⁸⁰ · f (m/k) b log b` | `3 f m b log² b` |
| larger side | `f a log³ b / (m k)` | `f a log⁴ b / m`, less `(r + 6k)` budgets |
| as a bound on `m` | `m² ≤ x log² b / (4·10⁶·e¹⁸⁰)` | `m² ≤ x log b (log b − 7 − (m − 1)/k) / 3` |
| upper exponent of the smaller side | `6.5 L + B + 1.2 ℓ + c + O(1)` | `11.5 L + B + 2.2 ℓ + c + O(1)` |
| lower exponent of the larger side | `6.5 L + B + 3 ℓ − O(1)` | `11.5 L + B + 4 ℓ − O(1)` |
| slack in the calculus | `1.8 ℓ − c − O(1)` | `1.8 ℓ − c − O(1)` |
| origin of the degree in `m` | exactly `m` low Hodge–Tate jumps among `r` | auxiliary definite space of rank `12m + 1 − j` |

The constants `O(1)` are about `205` in (B1), of which `195.2 = log(4·10⁶·e¹⁸⁰)`, and about `10` in (B4). They do not matter against `ℓ ≥ 10¹² c ≥ 6.4·10¹³`; the source has `64 ≤ P.constantBound`. [`le_constantBound`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L53-L60) The coefficient `1.8` is the true slack `2 ℓ` of `log² b`, less the `ℓ/5` that the upper exponent of `f` gives away.

[derived] **Answer to the question of the brief.** The saving `1/m` is tight against two simultaneous bottlenecks of the same order, `f m b · polylog(b)` per lift and per dimension, against the budget `f a · polylog(b) / m`. One is `ℓ`-adic and one is archimedean. They are independent in origin and both sit in the cost of one lift.

### 2.5 Two ties that come from rounded statements

**(B2) The multiplier bound.** [read] `h_budget : D.f * D.m / D.k * D.b + 3 * D.x ^ 34 ≤ D.denominatorBudget := D.le_of_hasLogBound`. In true sizes this is `m² ≤ x log³ b`, a tie in `log x`. [`h_budget`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/HeckeValues/TwistedValueHeights.lean#L880) The left side comes from `norm_map_mul_intVacuum_le`, whose proof needs

```lean
  have h_exponent : 12 * D.f * Real.log D.M + 2 * D.f * D.lossFactorCount * Real.log lossBase +
      12 * (P.constantBound * D.q₁ ^ 2) ≤ D.f * D.m / D.k * D.b := by
    rw [h_lossBase, lossFactorCount]
    exact D.le_of_hasLogBound
```

with `lossFactorCount = ⌈6 b / k⌉₊` and `lossBase = 2 b + lossFactorCount`. [`norm_map_mul_intVacuum_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Sharpness/BoundAttained.lean#L332-L336) · [`lossBase`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Sharpness/BoundAttained.lean#L338) · [`h_exponent`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Sharpness/BoundAttained.lean#L363-L366) · [`lossFactorCount`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Sharpness/NearPairs.lean#L230)

[derived] The quantity that is proved small is about `12 f (b/k) log(2b)`. The statement replaces `12 log(2b)` by `m`, which uses `m ≥ √x ≥ (log b)⁵⁰`: a lower bound on `m`. With the size that is proved, the comparison with the budget would read `12 m log(2b) ≤ x log³ b`. It does not bind.

**(B3) The level prime `N` in the index.** [read]

```lean
def allowedLoss (p : ℕ) : ℝ :=
  if p ∈ D.smallNonsplitPrimes then 2 * D.loss p else if p = D.N then (2 * D.m * D.f * D.b : ℝ) else
    0
…
  let T : ℝ := 2 * D.f * D.a * D.logB ^ 2 * D.logX₁ * 2
…
    · -- The level `N` takes `c = 1`.
      calc 2 * D.m * D.f * D.b * Real.log p
        _ ≤ T / (1 : ℕ) := by
          rw [hN]
          exact D.le_of_hasLogBound (by grind [log_nonneg, scale_inequalities])
```

[`allowedLoss`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/Estimates.lean#L316-L320) · [`sum_allowedLoss_mul_log_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/Estimates.lean#L338-L348) · [the level](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/Estimates.lean#L378-L383) · [`log N ∈ [m log b, 30 m log b]`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/LevelAndTwists.lean#L234)

[derived] With `log N ≤ 30 m log b` this is `15 m² ≤ x · log b · log x₁`, again a tie in `log x`. [read] The exponent `2 m f b` comes from `exists_colengthDvd_upIntegralForms_pow : ∃ e, e ≤ m f b · D_X ∧ …`, proved with `e = l (ϱ + 2)`, `k l ≤ D_X · f a` and `h_size : (ϱ + 2) a ≤ m b k`. [`exists_colengthDvd_upIntegralForms_pow`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ColengthAtLevel.lean#L273-L281) [derived] So what is proved is `e ≤ D_X f a (ϱ + 2) / k`, and `m = 2ϱ + 2`. The stated bound is larger by the factor `m b k / ((ϱ + 2) a) ≈ 2k / x`, about `x⁴`. With the proved exponent the comparison at `N` would read `m² ≲ k · log b · log x₁`. It does not bind.

### 2.6 Other comparisons that involve `m`

[read] [derived] Each of these has `m` to a higher degree on the smaller side. None is a tie in `log x`.

| comparison | where | what it asks of `m` |
|---|---|---|
| `h_error : m · slack ≤ errorUnit / 2`, `slack = f · 25 log b · (b + a/x₁ + n_m h²)`; comment: "`m b ≤ a`" | [`ArchimedeanSize` 307–323](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean#L307-L323) | `50 m ≤ x log² b` |
| `γ_p · lowColumns ≤ a / (p m)`, from `2 (κ + x⁶⁰) / p` with `κ ≤ b` | [`JetExponent` 390–399](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/JetExponent.lean#L390-L399) | `2 m ≤ x` |
| `h_stirling : m (1 + log a / 2) ≤ a log b` | [`ArchimedeanSize` 113](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean#L113) | `m ≲ a` |
| `rest_small`, Theorem B: terms `m · f r / x`, `m² ∑ log κ` and `f m ϱ log(M rd_E)` against `f k log b / 4` | [`FillingAdmissible` 671–675](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/FillingAdmissible.lean#L671-L675) | `m ≲ x log b / 8` and `m² ≲ k / 48` |
| `pow_le_k : 1000 (2ϱ + 2)⁹ ≤ k`, Theorem B | [`Setup` 118–119](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Setup.lean#L118-L119) · [discharged](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/FillingData.lean#L508) | `m ≤ (k/1000)^(1/9)`, about `x^(5/9)` |
| `towerExp_le : s ≤ 32 log x` with `2 ^ s = m ^ 22` | [`AdmissibleData` 121–122](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L121-L122) | `m ≤ x^(32 ln 2 / 22) ≈ x^1.008` |
| `h_cost : m · m · (t x₁) ≤ b` in Theorem C, and its double | [`LongForms` 193](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L190-L194) · [231](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L229-L231) | `m² ≤ b / (t x₁)` |
| `hundred_mul_m_le_k` | [`Magnitudes` 572](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L571-L572) | `m ≤ k / 100` |
| `h_low_le : 2 m Δ ≤ h²`, `h = r⁸` | [`CrystallineDefect` 74](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/LocalLoss/CrystallineDefect.lean#L74) | `m ≤ r⁸ / 4` |

[derived] The nearest of them to `√x` is `1000 m⁹ ≤ k`: its slack above `2√x` is about `x^(1/18)`.

[read] The lower half `m ≥ √x` is used in the construction of the tower (§2.1), in `ten_thousand_le_m`, in `log N ≥ m log b`, in the majorant of (B2), and in the last step, which turns `log⁶ b / m` into `log⁶ b / √x`. [`ten_thousand_le_m`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L435-L436) · [last step](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L85) I did not list every lower-bound use.

### 2.7 The candidates named in the brief

| candidate | verdict | basis |
|---|---|---|
| `defectBound` against `denominatorBudget` | **binds**, as (B1), in the summed form `∑_l localDefectBound_l log l ≤ denominatorBudget` | §2.4 |
| archimedean size of one lift | **binds**, as (B4) | §2.4 |
| carrying index `2δ` | does not involve `m` | [read] The index is `#t · finrank · 2 errorUnit` with `#t · finrank ≤ 5 d log(1 + 2b²)`, per dimension `10 log(1 + 2b²) · f a log³ b`. Its one entry with `m` is `allowedLoss` at `N`, the formal tie (B3). [`star_inequality`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L87-L88) · [index step](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L120-L129) |
| rank leakage `(d − n) · mainAmount` | costs nothing in the readable edition | [read] "as `mainAmount + loss ≥ 0` and `n ≤ targetDim`, the terms `targetDim · mainAmount` cancel": `h_main` uses `mainAmount_nonneg`. [comparison step](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L130-L141) The compact edition pays `4 b⁻² · b² x⁹⁹` per dimension instead (§3.8). |
| completion to a basis | does not involve `m` | [read] At most `4d/b²` auxiliary forms, each costing `2 x₁² b² + b`, cost `d b` in total. [`mul_completion_cost_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L117-L131) |
| final assembly | does not involve `m` | [read] `h_err` bounds the absolute value of `2 err` by `f a log⁵ b`, with `err = 4 loss + 2 indexPerDim`. [`h_err`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L151) |

### 2.8 Beyond `√x`

[read] **The normalisation.** The bound on the remainder is the main inequality divided by `m · a · #Φ_b`. The readable proof passes from `f a log⁵ b / m / (a · #Φ_b)` to `φ(q₀) · log⁶ b / m`. The compact proof says: "the first term is `f log⁵ b / (m #thick) ≤ φ(N₀) log⁶ b / √x`, and `log b = x ^ ε`". So the saving is `log⁶ b / m` for whatever `m` the data carry, and a larger `m` would give a better bound. [readable](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L57-L67) · [compact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L161-L167) · [compact `remainder_eq`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L84-L87)

[derived] **How far `m` could go.** In true sizes (B1) holds as long as `m ≤ √x · log b / (2·10³·e⁹⁰)`, and (B4) as long as `m ≤ √x · log b / √3`, up to its lower terms. In the calculus as written the upper exponent of `m` could be raised by `η log x` as long as `2η log x < 1.8 log log b − c − O(1)`, that is, `m` could grow by a factor of about `(log b)^0.9`. Three consequences:

- `[√x, 2√x]` is a chosen interval. It lies a factor of about `log b` inside the edge at which (B1) and (B4) fail.
- No comparison of the proof forces `m² ≤ C · x` with a fixed `C`. What the two comparisons force is `C · m² ≤ x · log² b`.
- With `m` at the edge the bound `φ(q₀) log⁶ b / m` would become `C · φ(q₀) · log⁵ b / √x`. It stays above `x^(−1/2)`. A power of `log b` is gained, and the exponent `1/2` is not beaten.

[derived] **What fails.** Put `m = x^(1/2+η)` with `η > 0` and keep everything else. (B1) and (B4) need `C · x^(2η) ≤ log² b`, with `C = 4·10⁶·e¹⁸⁰` and `C ≈ 3`. The data guarantee `(log b)¹⁰⁰ ≤ x` and nothing better.

- For `η ≥ 1/100` both fail for every admissible datum.
- For `0 < η < 1/100` they hold only for data with `log b ≥ √C · x^η`.
- In the calculus as written both fail once `η ≥ 0.9 · log log b / log x`, in particular for every `η ≥ 0.009`.
- The family that proves the theorem has `log b ∈ [x^ε, x^ε + 1]`. There `η < ε` is forced, and the bound `φ(q₀) log⁶ b / m` improves from `x^(−1/2+6ε)` to no better than `x^(−1/2+5ε)`. The theorem "for every `ε > 0`" is unchanged. [guide, sizes](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L108) · [guide, exponent](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L127)

[derived] **The trade-off.** The gain of the main inequality is `m · rem`, linear in `m`. Its error is `f a · polylog(b)` from Theorems A and B plus `m` times the cost of one lift from Theorem C, and that cost is `f m b · polylog(b)` by (B1) and (B4). So

`m · rem ≲ (f a + f m² b) · polylog(b)`, and after division by `m a #Φ_b`: `R(x) ≲ polylog(b) · (1/m + m/x)`.

Up to powers of `log b` the two terms balance at `m ≍ √x`; with the powers kept, at `m ≍ √x · log b`. The interval `[√x, 2√x]` lies just below the balance, where the term `1/m` dominates. The lifts mimic multiplicity, and each added lift costs as much as it gains once there are about `√x · log b` of them.

[read, note] The upstream note describes the same choice from the other side: "for the von Mangoldt sum of length X, Claude's suggested length of chain of theta lifts, in view of each mimicking multiplicity, was √X", and, in its timeline, "precise computation of the "cost" of each lift, showing that one would stop at 2/3 a priori, attempt to get a main term and transfer constant to a function field or kill via twisting, need for "division"". [inferred] A cost of one lift larger by one more power of `m` gives `R ≲ 1/m + m²/x`, balanced at `m ≍ x^(1/3)`, which is a zero-free half-plane `re s > 2/3`. This matches the number; the note does not explain it.

### 2.9 A cross-check from the analytic end

[derived] Suppose that for some `η > 0` admissible data existed for every large `x` with `m ≥ x^(1/2+η)`, `log b ≤ x^(η/7)` and all comparisons of the proof valid. Then `Data.primeRemainder_le` and the treatment of the cut-off `x₁` would give `R_{q₀}(x) ≤ x^(β−1)` for all large `x`, with some `β < 1/2`.

1. [read] The transform of the remainder is polar with residue function `r(s) = n(s) / (φ(q₀) s (1 − s))`, `n(s) = ∑_ψ (ord_s L(ψ) − ord_s L(ψχ_K))`, and `IsPolar.landau` concludes `r(ρ) = 0` for `re ρ > β` from the one-sided bound and from `0 ≤ re r(s)` at real `s > β`. [`isPolar_primeRemainder`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean#L405-L418) · [`IsPolar.landau`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/Landau.lean#L212-L220) · [`Data.primeRemainder_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L27-L35)
2. [derived] By the repository's theorem `LFunction_eq_zero_re`, the zeros with `0 < re s < 1` lie on `re s = 1/2`. So at real `s > β` the sign condition reduces to `n(1/2) ≥ 0`.
3. [derived] Granting it, `n(ρ) = 0` at every `ρ` on the critical line: the zeros of `∏_ψ L(s, ψ)` and of `∏_ψ L(s, ψχ_K)` there would agree with multiplicities. The classical zero-counting formula forbids this. The conductor of `ψχ_K` is `d` times that of `ψ`, so the twisted product has `φ(q₀) (T/π) log d + O(log T)` more zeros up to height `T`.

So no such family of data exists unless `n(1/2) < 0`. The exponent `1/2` cannot be improved by a choice of scales, and some comparison had to tie at `m ≍ √x`; §2.4 says which ones do.

Three inputs lie outside the repository or outside this pass. The zero-counting formula is classical and was not re-derived. The reduction at `x₁` is taken as in the repository's proof. The sign `n(1/2) ≥ 0` is [open]: it would follow from the non-vanishing of the central values involved, which the repository does not prove. If `n(1/2) < 0`, the hypothesis of Landau's lemma fails at the real point `1/2` and the argument is silent.

### 2.10 Coverage of the search

- [computed] [read] **The five files named in the brief.** [`AdmissibleData`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean) (362 lines) holds the field and has no call of the size calculus. [`OneSidedBound`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean) (269 lines) has none either and uses the lower half only. [`MainInequality`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean) (158 lines) has two calls, `4 / b² ≤ 1/2` and `h_err`, neither with `m`. [`Determinant/Twist/FitTwists`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/FitTwists.lean) (235 lines) defines `denominatorBudget` and has no call. [`Determinant/Twist/LongForms`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean) (250 lines) has five, and the two with `m` are the `h_cost` comparisons of §2.6. So these files hold the field and the budget, and not the binding comparisons. Those lie below `LongForms`, in `New/Congruences/FitTwistsExist` and `New/OneLift/LiftVolumeHeight`.
- [computed] 368 lines of the readable edition contain a call of a comparison lemma. 346 of them are uses. For 133 the compared inequality is on the line of the call. For 213 it is on earlier lines; of these, 69 mention `D.m`, `ϱ`, `D.N`, `lossFactorCount` or `denominatorBudget` within the nine preceding lines, and 65 more mention another quantity defined through the lifts.
- [read] I read all calls of the first kind that mention these names, and all 134 of the second kind, at the call site. The remaining 79 calls with the inequality on earlier lines mention none of these names nearby and were not expanded.
- [read] Of the size structures of Theorem B, the fields of `Filling` were expanded; `HasDeepLevelSizes` was not.
- So "no third binding comparison" is the result of a search with this coverage, not a proof of absence. The trade-off of §2.8 and the cross-check of §2.9 are consistent with it.
- [derived] The equivalences "in true sizes" replace each exponent by the quantity it bounds. I did not replay the exponent arithmetic of `grind`.

## 3. Part 2 · `grh-compact/` against `grh/`

### 3.1 Counts

[computed] Lines are counted under `src`. "Code" excludes blank lines and comments, with nested block comments and strings respected.

| | `grh/` | `grh-compact/` |
|---|---|---|
| files in the archive | 818 | 807 |
| `.lean` files | 805 | 796 |
| modules under `src` | 803 | 794 |
| of these in `Lib` | 495 | 573 |
| of these in `New` | 306 | 219 |
| top-level modules (`Main`, `Statements`) | 2 | 2 |
| physical lines | 477,124 | 112,827 |
| non-blank lines | 432,527 | 95,030 |
| code lines | 299,902 | 76,149 |
| code lines in `Lib` | 177,492 | 51,280 |
| code lines in `New` | 122,391 | 24,850 |
| bytes | 30,050,271 | 7,420,187 |

[read] The counts agree with the documents: "About 300,000 lines of code; 433,000 non-blank lines with comments; 477,000 lines in all", "About 76,000 lines of code; 95,000 non-blank lines with comments; 113,000 lines in all", and "`Lib` has 495 files and 177,492 lines of code. `New`, `Main` and `Statements` have 308 files and 122,410 lines." [readable README](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/README.md#L33-L35) · [compact README](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/README.md#L33-L35) · [`INDEX.md`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L7)

[derived] The compact edition has a quarter of the code (ratio `0.254`) in almost as many modules. `Lib` has 78 more files and 29% of the code. Removing comments cannot do this: the count already excludes them.

### 3.2 Layout

[computed] `New` in the readable edition has eight folders that follow the order of the argument. In the compact edition it has 21 topic folders. Files and code lines:

| readable `New` | files | code | | compact `New`, grouped as in its guide | files | code |
|---|---|---|---|---|---|---|
| `Reduction` | 17 | 3,527 | | set-up and end: `Data`, `Endgame`, `Main.lean` | 12 | 1,057 |
| `UpperBound` | 55 | 21,744 | | Theorem A: `Curve`, `Columns`, `TwistedHecke`, `Core`, `Seesaw` | 50 | 5,194 |
| `Derivatives` | 23 | 7,669 | | Theorem B: `Filling`, `RealPlace`, `DiscreteSeries` | 54 | 7,769 |
| `Spanning` | 91 | 39,368 | | Theorem C: `Heights`, `Rows`, `Exchange`, `Trace`, `GaloisRep`, `Forms`, `SiegelWeil`, `Weil` | 61 | 6,100 |
| `Determinant` | 33 | 13,759 | | Theorem C, twists: `Selmer`, `Patching`, `Lift` | 42 | 4,730 |
| `OneLift` | 24 | 10,681 | | | | |
| `Congruences` | 53 | 22,283 | | | | |
| `Appendix` | 9 | 3,328 | | | | |
| `Main.lean` | 1 | 32 | | | | |
| total | 306 | 122,391 | | total | 219 | 24,850 |

[read] The grouping is the compact guide's: "The other folders serve mainly A (Curve, Columns, TwistedHecke, Core, Seesaw), B (Filling, RealPlace, DiscreteSeries) and C (Heights, Rows, Exchange, Trace, GaloisRep, Forms, SiegelWeil, Weil; for the twists, Selmer, Patching and Lift)." [compact guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/GUIDE.md#L11) [derived] By that grouping Theorem C holds 10,830 of the 24,850 code lines of the compact `New`.

[computed] `Lib` has the same sixteen folder names in both editions, with different contents. Files and code lines, readable against compact: `Adelic` 54 / 16,465 against 56 / 4,336; `Analytic` 10 / 2,555 against 5 / 510; `CM` 16 / 5,566 against 11 / 1,249; `ClassField` 42 / 14,573 against 55 / 4,383; `Cohomology` 30 / 12,780 against 45 / 4,687; `Cyclotomic` 5 / 2,522 against 5 / 671; `DiscreteSeries` 40 / 15,726 against 50 / 3,982; `GLn` 13 / 5,063 against 16 / 1,102; `GaloisRep` 31 / 12,446 against 32 / 3,234; `General` 68 / 16,983 against 82 / 5,107; `LocalGL` 13 / 6,025 against 23 / 2,265; `PadicComparison` 18 / 7,164 against 24 / 2,366; `PadicHodge` 24 / 10,326 against 37 / 3,792; `Shimura` 43 / 18,884 against 52 / 5,972; `SiegelWeil` 27 / 9,707 against 13 / 1,700; `Weil` 59 / 20,644 against 67 / 5,924. The readable `Lib` also has two top-level files (`Base.lean`, `Speed.lean`, 63 code lines).

[computed] Two folders show that the content differs and not only the cutting.

- `Lib/Analytic`. Readable: `DirichletTheta`, `EntireLFunction`, `Landau`, `PolyaVinogradov`, `Primes`, `QuadraticTwist`, `ZeroSymmetry` and `PrimeNumberTheorem/{LFunctionGrowth, Tauberian, ZeroFreeRegion}`. Compact: `DirichletTheta/MellinTheta`, `Landau/PolarLandau`, `PolyaVinogradov/PolyaVinogradov`, `Primes/AuxiliaryPrimes`, `QuadraticTwist/ZeroFreeTwist`. The compact edition has no prime number theorem (§3.8).
- `Lib/PadicHodge`. Readable: 24 files, among them `Kisin/` with 8 files and 5,690 lines. Compact: 37 files in the folders `BlochKato`, `Characters`, `Comparison`, `Crystalline`, `Herr`, `Limit`, `PeriodRings`, `TateSen`, `WachGamma` (3 files) and `WachKisin` (9 files); there is no folder `Kisin`.

### 3.3 Top-level files

[computed] Byte-identical in the two editions: `src/Statements.lean`, `Challenge.lean`, `scripts/PrintAxioms.lean`, `comparator.json`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `LICENSE` and `.gitignore`. Different: `src/Main.lean`, `NOTICE`, `README.md`, `GUIDE.md` (155 lines against 24), `ATTRIBUTION.md` (253 against 194), `REFERENCES.md` (368 against 290). `CONTENTS.md` (1,232 lines) and `INDEX.md` (371 lines) exist only in the readable edition. The archive holds no PDF and no other overview file.

[read] `src/Main.lean` proves the same five theorems by the same five terms in both editions; the readable one adds docstrings. The `NOTICE` files say: "src/Statements.lean and the names and types of the five theorems in src/Main.lean are taken from that proof unchanged". [readable `Main.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Main.lean#L1-L22) · [compact `Main.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean#L1-L13) · [`Statements.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Statements.lean#L1-L16) · [`NOTICE`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/NOTICE#L6-L7)

### 3.4 What the editions say about each other

- [read] Root: "The proof is based on Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf). This repository is a shorter version". "`grh/`: readable edition, about 300,000 lines. Start at `grh/GUIDE.md`." "`grh-compact/`: the same five theorems, about 76,000 lines." "The proof has passed machine checks only, listed in each folder's README. No mathematician has read it through, and no paper comes with it." [root README](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/README.md#L9-L16) · [status](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/README.md#L33-L34)
- [read] Both editions: "This project is a shorter rewriting of Levent Alpöge's Lean proof (see <https://alpo.ge/remark.pdf>). It follows that proof's method; many steps are proved by other arguments, and parts of it, mostly background material, were ported from there and then rewritten." [readable](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/README.md#L10) · [compact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/README.md#L10)
- [read] Each about the other: "A compact edition, about 76,000 lines, is in ../grh-compact; some of its steps use other arguments." "A readable edition, about 300,000 lines, is in ../grh; some of its steps use other arguments." [readable](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/README.md#L12) · [compact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/README.md#L12)
- [read] Compact: "The proofs are written to be short, not to be easy to read." [compact README](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/README.md#L33)
- [read] Scope, both: "All moduli N ≥ 1 and all characters are covered, primitive or not. The last three theorems say nothing about zeros with re s ≤ 0." [readable](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/README.md#L22) · [compact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/README.md#L22)

### 3.5 The data

[read] The compact structure:

```lean
/-- Admissible data: scales x, x₁, b; exponent s and numbers m, r; thick places with a
three-term condition; primes g₀ ≠ g₁ and an integer of K of norm g₀g₁; existence of primes ≡
1 mod M_ω² in short windows. -/
structure Data (P : Parameters) where
  /-- `logX = log x`, `logB = log b`, `logX₁ = log x₁`: the sizes are chosen on the logarithmic
  scale. -/
  (logX logB logX₁ : ℝ) (s m r : ℕ) s_le : s ≤ 32 * logX
  thick : Finset _
  g : Fin 2 → ℕ
  piG : 𝓞 P.K
  scale : 1e12 * P.c ≤ log logB ∧ 100 * log logB ≤ logX ∧ 1e6 * logX ≤ logX₁ ∧ 1e6 * logX₁ ≤ logB ∧
    6 * log logX₁ ≤ log logB
  m_mem : ↑m ∈ Icc (exp (logX / 2)) (2 * exp (logX / 2))
  r_mem : ↑r ∈ Icc (exp (5 * logX)) (3 * exp (5 * logX))
  m_pow : ∃ e, m = 2 ^ (e + 1) ∧ s = (e + 1) * 22
  …
  exists_prime_window : ∀ U ∈ Icc (100 * logB) (2 ^ s), ∃ p, p.Prime ∧ p ≡ 1 [MOD P.Mω s ^ 2] ∧
    log p ∈ Icc U (U + √logB)
```

[compact `Data`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L19-L45) · [readable `New.Data`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L71-L167)

| item | `grh/` | `grh-compact/` | status |
|---|---|---|---|
| scales | integers `natX`, `natX₁`, `natB` with `exp logX = natX` and so on | reals `logX`, `logB`, `logX₁` only | changed: integrality dropped |
| inequalities between the scales | five fields | one field `scale`, the same five inequalities | same |
| `m_mem`, `r_mem` | [113–116](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L113-L116) | [31–32](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L31-L32) | identical |
| `2 ^ s = m ^ 22`, `s ≤ 32 log x` | `exists_m_eq_two_pow`, `towerExp_le` | `m_pow`, `s_le` | identical |
| divisibility | `dvd_natB : q₁ x₁ ∣ b` | none; `a`, `b₁`, `b₂` are rounded up to multiples of `N₁` | changed |
| `a` | `natX * natB` | `roundUp (x · b)`: "least multiple of N₁ that is at least xb" | changed |
| distinguished places | `bPlaces`, of class `−1`, with `towerDeg ≤ #bPlaces · log b` and `sparse : P.IsSparse …` | `thick`, with `thick_eq_neg_one_mod` and an explicit `three_term` condition | changed in form |
| weights | field `weight`, equal to `b` on `bPlaces` and `x b / x₁` elsewhere | definitions `b₁`, `b₂`, `nominalWeight = a/x` or `a/x₁`, `w j σ = b_i + j h + h₂` | changed |
| level primes | `levelPrime i ∈ [b¹⁰, b¹¹]`, `≡ 1 mod q₂²`, with `piMBar` | `g i ∈ [b¹⁰, b¹¹]`, `≡ 1 mod N₁ d`, `Mω² ∣ g i − 1`, with `piG` | same range, conditions restated |
| level `N` | fields `N`, `N_prime`, `N_modEq_one_q₂_sq`, `log_N_mem`, `piN`, `piN_mul_star` | no field; `exists_prime_window` supplies primes with `log p ∈ [U, U + √log b]`, and `N` is chosen from it | changed |
| ranks | `k = r + 1 − m`, `t = 5r`, `n j = k + j (t + 1)`, `halfGap = r⁸` | the same, with `h₂ = r⁸` | identical |
| unit of error | `errorUnit = f a log³ b` | `budget = f a log³ b` | identical formula |
| jet size | `log j! + j log (M / Ω)` | `log j! − j log (Ω / gProd)` | identical formula |
| main amount | `mainAmount = m k · directionAmount`, `directionAmount = ∑_σ (jetSize (weight σ) − primeSum (weight σ) σ)` | `mainHeight = m k · dirCost`, `dirCost = ∑_σ (jetSize (w 0 σ) − primeSum (nominalWeight σ) σ)` | same shape, different arguments |

[compact definitions](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L78-L151) · [compact `N`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean#L145) · [compact guide, letters](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/GUIDE.md#L16-L22) · [`mainHeight`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L32)

[read] **The second cut-off is moved after the data are built.** The compact proof of the one-sided bound replaces `logX₁` inside the data, with `u` a point of a window `[t, t²]`, `t = 10⁶ log x`:

```lean
  -- move `log x₁` to a point `u` of the window where `R_{N₀} - (#tops / #thick) R₁ ≤ x ^ (-10⁶)`
  obtain ⟨u, ⟨a, b⟩, w⟩ := W (towerDeg D.s / #D.thick) ⟨by bound, D.le_of_hasLogBound⟩
  let D' := {D with logX₁ := u, scale := by grw [b, l] <;> grind}
```

[`D'`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L157-L159) [derived] The update needs a new proof of one field only, because `scale` is the only field of the compact structure that mentions `logX₁`. In the readable structure `natX₁`, `exp_logX₁`, `dvd_natB` and `weight_eq` depend on `x₁` as well. [readable fields](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L79-L138) [inferred] Dropping the integer scales and the divisibility `q₁ x₁ ∣ b` is what makes this step possible.

[computed] [read] The sparse condition has a source in the readable index: "Behrend's construction for several equations at once", with the remark "This concerns `exists_three_term_free`". That lemma is named in one file of each edition. `IsSparse` occurs in 2 files of the readable edition, and `three_term` in 3 files of the compact one. [index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L118)

[open] Whether `thick_eq_neg_one_mod` with `three_term` is equivalent to `placeClass_of_mem_bPlaces` with `IsSparse` was not checked.

### 3.6 The lattice and the index

[computed] Whole-word occurrences in `.lean` files, as files / occurrences.

| identifier | `grh/` | `grh-compact/` |
|---|---|---|
| `TwistedLattice` | 5 / 27 | 0 |
| `targetLattice` | 4 / 21 | 0 |
| `targetForms` | 7 / 43 | 0 |
| `integralVectors` | 3 / 13 | 0 |
| `CovolumeLe` | 3 / 15 | 0 |
| `covolume_add_index_nonneg` | 3 / 5 | 0 |
| `IsAuxiliaryForm` | 1 / 3 | 0 |
| `denominatorBudget` | 6 / 47 | 0 |
| `defectBound` | 4 / 46 | 0 |
| `IndexLe` | 4 / 26 | 3 / 6 |
| `HeightLe` | 11 / 75 | 10 / 44 |
| `integralForms` | 14 / 59 | 8 / 16 |
| `integral_forms_long` | 2 / 5 | 2 / 4 |
| `one_determinant` | 0 | 3 / 3 |
| `covolumeSq` | 0 | 3 / 9 |
| `crude_rows` | 0 | 3 / 4 |
| `IsFitFamily` | 0 | 9 / 21 |
| `rowDim` | 0 | 8 / 25 |
| `dirCost` | 0 | 7 / 17 |

[read] **Readable edition.** `TwistedLattice` is a structure: maps `Θ_ξ` to inner product spaces, a lattice at each `ι`, a predicate `IsAllowed`, integrality of pairings, and rational coordinates for the trivial twist. `D.targetLattice` instantiates it with `lift := D.Θ`, `IsAllowed l ϑ := l.Coprime ϑ.normQ` and `lattice _ ι := integralForms ι.place`. The integral vectors are the intersection over all allowed twists, and the index uses one matrix for all of them:

```lean
def integralVectors (ι : PrimePadicIso) : Submodule ι.integers V :=
  ⨅ (ξ : T) (_ : L.IsAllowed ι.prime ξ),
    (L.lattice ξ ι).comap ((L.lift ξ).restrictScalars ι.integers)

/-- … The matrix does not depend on the twist. -/
def IndexLe (y : S → V) (δ : ℝ) : Prop :=
  ∃ e : ℕ → ℝ,
    (∀ l : ℕ, 0 ≤ e l) ∧
    (∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l * log l ≤ δ) ∧
    ∀ ι : PrimePadicIso, ∃ u : Matrix S S ι.integers,
      ι.Carries u y (L.integralVectors ι) (e ι.prime)
```

[structure](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L105-L134) · [`integralVectors`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L144-L148) · [`IndexLe`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L156-L164) · [`CovolumeLe`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L272-L276) · [`covolume_add_index_nonneg`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L467-L488) · [`targetLattice`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L56-L83)

[read] **Compact edition.** There is no lattice object. The index is defined on the rows directly:

```lean
/-- Index at most δ: some e has ∑_{l∈U} e_l ≤ δ for all finite U; for ι above l, ϑ prime to l, an
O_ι-matrix u with |det u| ≥ exp(−e_l) turns y into rows with ι-integral lifts `Data.Θ`. -/
def Data.IndexLe {n} (y : Fin n → D.rows) δ := ∃ e : ℕ → ℝ, (∀ U, ∑ l ∈ U, e l ≤ δ) ∧
  ∀ l [Fact l.Prime] (ι : PadicPlace l) ϑ, l.Coprime ϑ.levelNorm → ∃ u :
  Matrix _ _ embValRing, (-e l).exp ≤ ‖ιₚ u.det‖ ∧ ∀ i, D.Θ ϑ (∑ k, u i k • y k) ∈ integralForms ι
```

[compact `IndexLe`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L128-L132) The covolume is `covolumeSq (D.Θ 1 ∘ y) σ`, the absolute value of the Gram determinant of the `σ`-conjugated values, defined in `Lib`. [`pairingMatrix`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/LevelForms.lean#L199-L202) · [`covolumeSq`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/LevelForms.lean#L204-L206)

[derived] Three differences, in decreasing weight.

1. **The matrix may depend on the twist.** In the compact definition `∃ u` stands after `∀ ϑ`. In the readable one a single `u` carries the family into the intersection over all allowed twists. So the compact condition is formally the weaker one. What it keeps uniform in the twist is the loss `e l`, not the matrix. Whether the two conditions coincide on these objects was not examined. [open] Integrality is still extrinsic in both: a row is integral at `ι` through the lifts `Θ_ϑ` at twists of level prime to `l`.
2. **The bookkeeping of `e`.** Readable: `e l ≥ 0` is a valuation, summed with weights `log l` over sets of primes. Compact: `e l` is already on the logarithmic scale, `|det u| ≥ exp(−e l)`, summed without weights over all finite sets. A readable `e l` corresponds to the compact `e l · log l`.
3. **No abstraction.** The product formula is not stated for an abstract lattice but for one determinant.

[read] The product-formula step of the compact edition is the lemma `one_determinant`. Its data are a basis `x` of `W`, maps `u ϑ` to inner product spaces, one twist `θ ι` for each `ι`, and sets `Λ ι j` in the space of `θ ι`, one for each embedding `j : ℂ → ℂ_l`. Its hypotheses: "for all ι at l and j : ℂ → ℂ_l the pairing of Λ ι (j∘conj) with Λ ι j is j-integral and a complex matrix m with |j(det m)| ≥ exp(−e l)·|j(γ ι)|^k recombines u (θ ι) ∘ x into Λ ι j". Its conclusion: "the squared-volume ratios of u (θ ι) to u o have height ≤ α + 2δ + kg". So at each `ι` it asks for matrices at the one twist `θ ι` only, one for every embedding `j`. `heightLe_volume_rows` takes them from the index at the pair `(j, θ ι)` and extends them by the scalar of the auxiliary rows. [`one_determinant`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L124-L136) · [`heightLe_volume_rows`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L36-L58)

[read] The readable proof uses the twist-independence at this point: "Take the matrices of the index at `ι` and at `ῑ`. Both serve for the twist `ξ_ι`, as `ι` and `ῑ` have the same prime and the matrices do not depend on the twist." [readable proof comment](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L460-L463) [derived] What that step needs is a matrix for the place `ῑ` at the twist chosen for `ι`. A definition that gives a matrix for every pair of a place and an allowed twist supplies it. So twist-independence of the matrix belongs to the readable formulation, and the product formula does not need it.

[computed] Sizes of the two lattice layers: `New/Reduction/Lattices/` has 3 files and 1,014 lines (`TwistedLattice` 516, `Colength` 264, `Heights` 234). `New/Heights/` of the compact edition has 2 files and 226 lines (`OneDeterminant` 149, `Heights` 77), and `OneDeterminant.lean` also holds the greedy covering lemma `exists_few_translates`, which the readable edition keeps under `New/Spanning/SecondMoment`. [compact file head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L3-L10) · [compact `exists_few_translates`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L97) · [readable `isSpread_of_second_moment`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/FewTranslates.lean#L320)

### 3.7 Theorems A, B, C and the main inequality

[read] The statements have the same shape.

| | `grh/` | `grh-compact/` |
|---|---|---|
| Theorem C | `targetDim * (mainAmount - 3 * (f * a * logB ^ 4)) ≤ c + 2 * δ` under `hn : (1 - 4 / b ^ 2) * targetDim ≤ n`, `IndexLe y δ`, `CovolumeLe y c` | `rowDim * (mainHeight - 3 * (logB * budget)) ≤ V + 2 * δ` under `hn : (1 - 4 / b ^ 2) * rowDim ≤ n`, `IndexLe y δ`, `∀ σ, covolumeSq (Θ 1 ∘ y) σ ≤ exp V` |
| main inequality | `m * totalRemainder ≤ f * a * logB ^ 5` | `m * remainder ≤ logB ^ 2 * budget` |
| index per dimension | `10 log(1 + 2b²) · errorUnit` | `5 log(1 + b²) · budget` |
| one-sided bound | `primeRemainder d q₀ y ≤ y ^ (-1 / 2 + ε)` | `primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1)` |
| names of A and B | `span_short_integralRamified_eq_top`, `indexLe_normalizedPoincare`, `enough_forms` | `Data.short_forms`, `Data.enough_forms` |

[readable C](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L208-L217) · [compact C](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L60-L64) · [readable main inequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L82-L88) · [compact main inequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L117-L121) · [readable one-sided bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L197-L202) · [compact one-sided bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L147-L150) · [compact A](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L134-L141) · [compact B](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L170-L175) · [compact family](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L75-L81) · [readable index, last step](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L15-L23)

[derived] `logB * budget = f a log⁴ b` and `logB ^ 2 * budget = f a log⁵ b`, so Theorem C and the main inequality are the same formulas in the two editions, for main amounts and remainders that are defined with slightly different arguments (§3.5).

### 3.8 Arguments that differ

1. [read] **Product formula.** Abstract twisted lattice with `covolume_add_index_nonneg` against `one_determinant` (§3.6).
2. [read] **Completion to a basis.** Readable: auxiliary forms `y` with `γ ϑ • Θ_ϑ y` integral and `‖Θ₁ y‖² ≤ exp(2 x₁² b²)`, where `|γ ϑ|` is a power of the norm of the modulus times `m²` turn ratios. Compact: `crude_rows`, where a nowhere-zero `c(ϑ)` "costs 2m² squares" and the bound is `exp(x₁² b²)`. [readable `IsAuxiliaryForm`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L39-L65) · [compact `crude_rows`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CrudeRows.lean#L186-L194)
3. [read] **Missing dimensions.** Readable: a sign, `mainAmount + loss ≥ 0`. Compact: a crude bound, `-h ≤ b² x⁹⁹` and the share `4 / b²`, listed among the errors as "missing dimensions, Theorem B, `abs_mainHeight_add_remainder_le`: 4 b⁻² · b² x⁹⁹". [readable](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L130-L141) · [compact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L128-L141) · [compact errors](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L108-L115)
4. [read] **The second cut-off.** Readable: the prime number theorem for the remainder at `x₁`, "known (Montgomery and Vaughan, Multiplicative Number Theory I, 2007, Cor. 11.19)", with `x₁ = ⌊exp(x^(ε/6))⌋`. Compact: a window lemma, "for large t and any X in [0, e^t] some u in [t, t²] has E(u) − X E'(u) ≤ e^(−t), which replaces a pointwise prime number theorem in progressions when the second scale of (⋆) is chosen"; `eventually_primeError_le_rpow` "lowers log x₁ into [t, t²], t = 10⁶ log x". [readable index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L20-L25) · [compact file head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L4-L9) · [`exists_window_sub_mul_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L69-L75) · [compact scales](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L88-L93) The data are changed for this step (§3.5).
5. [read] **Scales.** Readable: integer `x`, bound at large integers first. Compact: real scales, and the one-sided bound directly for all large real `x`.
6. [computed] **Background.** No prime number theorem in the compact `Lib/Analytic`; `WachKisin` and `WachGamma` in place of `Kisin` (§3.2).

### 3.9 The `√x` anatomy in the compact edition

[read] The field and the outlet are the same (§2.2). The spine comment says: "`m`, number of lifts: in [√x, 2√x]; the saving x^(-1/2) is 1/m". [spine, scales](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L94) The budget of one lift is the same: "each of the `m` lifts has height `D k (log b B₀ - 𝖴)`; `m k B₀ = budget` and `m k 𝖴 = h_main`", with `B₀ := budget / (m * k)`. [`heightLe_volume_ratio_sq`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L16-L27) · [`B₀`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwists.lean#L249-L250) · [`heightLe_liftVolume_ratio`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean#L97-L105)

- [read] **(B1).** `loss l = 10⁶ (m / k) (b₁ · v_l(g) + lambdaLoss h₂ b₁ l)` with the same `lambdaLoss` as `crystallineLoss`; `IsRowType.card_low_le : #{|u| ≤ 2 h₂²} · k ≤ r · m`; `rowBudget D ℓ = h₂²⁷ (…) + 4 f · loss D ℓ`; and the tie `∑ l ∈ T, rowBudget D l * log l ≤ D.B₀`, closed by two calls of `le_of_hasLogBound`. [`IsRowType`, `lambdaLoss`, `loss`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/DeterminantBound.lean#L62-L79) · [`rowBudget`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/RibetElement.lean#L34-L37) · [the tie](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwistsExist.lean#L38) · [its proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwistsExist.lean#L53)
- [read] **(B4).** The archimedean size is not stated as `f m b log² b`. It is stated against the budget: "if Q = ∅, all Aut(ℂ)-conjugates have squared norm ≤ exp(rB₀)", and for the comparison form "𝖧·‖gl ζ‖²_σ ≤ exp(2rB₀)·∑_a ‖σζ_a‖²". Here `r · B₀ = r f a log³ b / (m k)`, about `f a log³ b / m`. The same auxiliary space is there, "the definite space L⁺ = I_{3m−j} ⊕ I_{6m+1} ⊕ I_{3m}", and the degree is `d ≤ 31 m ∑_τ |DetIndex j τ|` with `|DetIndex j τ| ≤ b₁ + b₂ + h + m h`. [`lineMultiplier_integral_and_small`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineArithmetic.lean#L25-L32) · [`normSqAt_comparisonForm_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/ComparisonForms.lean#L128-L132) · [`L⁺`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L140-L141) · [`card_detIndex`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L189-L190) · [`exists_denom_linePolyCoords`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L245-L249) [inferred] The proof of the first statement ends with a size comparison closed by `le_of_hasLogBound`. By the degree bound it has the form `m f b · polylog(b) ≤ r B₀`. That is the tie of (B4), here stated directly against the budget. Its goal is produced by `simp` and `grw`, and I did not reconstruct it. [closing lines](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineArithmetic.lean#L69-L73)
- [read] **(B2).** `depth_indicator_jet : … ‖σ t‖ ≤ exp (D.f * D.m / D.k * D.b)`. [compact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/GluedFormTheta.lean#L33-L35)
- [read] **(B3).** `allowedLoss p = … ite (p = D.N) (4 * D.m * D.f * D.b) 0` and `e ≤ 4 * D.m * D.f * D.b * finrank ℂ D.Column`. The constants are `4` and `3 · loss`, against `2` and `2 · loss` in the readable edition. [`allowedLoss`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean#L83-L84) · [`e`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/LiftCharacters.lean#L129)

[derived] So the anatomy of §2 does not depend on the edition.

### 3.10 Verdict

[derived] `grh-compact/` is not the readable edition with comments stripped or modules merged. It is a separately organised development with other names, another lemma inventory, several changed definitions and at least four different arguments, which proves the same five statements from the same `Statements.lean`.

- **Unchanged mathematics.** The five scale inequalities, `m_mem`, `r_mem`, `2 ^ s = m ^ 22`, the ranks, the unit `f a log³ b`, the budget `B₀ = f a log³ b / (m k)`, the local loss `10⁶ (m/k)(b · v_l + λ_l)`, the count of low jumps, the height of one lift, the formulas of Theorem C and of the main inequality.
- **Changed definitions.** The data structure (§3.5), the lattice and the index (§3.6), and constants.
- **Changed arguments.** §3.8.

## 4. Part 3 · `INDEX.md`, `REFERENCES.md`, the READMEs and the upstream note

### 4.1 The documents

[computed] Documents in the archive: root `README.md` (39 lines); readable `README.md` (44), `GUIDE.md` (155), `INDEX.md` (371), `REFERENCES.md` (368), `CONTENTS.md` (1,232), `ATTRIBUTION.md` (253), `NOTICE` (18); compact `README.md` (43), `GUIDE.md` (24), `REFERENCES.md` (290), `ATTRIBUTION.md` (194), `NOTICE` (21). `ATTRIBUTION.md` lists declarations adapted from Mathlib and `CONTENTS.md` lists every file with its title; neither has mathematical statements beyond titles.

[read] **How `INDEX.md` sorts.** "`src/Lib` holds results classed as known in the literature and missing from Mathlib. It imports nothing from `src/New`. `src/New` holds the steps of the argument, the set-up, and known results stated on the data of this proof. This sorting is a working classification." Its sections are "The last step", "Steps of the argument" (with a column "related work"), "Known results" (with a column "sources") and "General lemmas". [head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L1-L11) · [steps](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L27-L30) · [known results](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L113-L115)

[read] **How `REFERENCES.md` grades.** "Only some of the citations were compared with their sources. The table lists the 228 citations that were part of the comparison." The states: "compared, place confirmed: 66", "not compared, no place given: 8", "place confirmed at second hand: 35", "work found, no place given: 119". "The citations of 122 other files were not part of this check". The compact file lists 196 citations. [readable](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L3-L10) · [compact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/REFERENCES.md#L3-L10)

### 4.2 (a) The size-against-divisibility engine

[read] The sources name the genre and cite works; they give no theorem numbers for the engine.

| file | what the head says | cited | state in `REFERENCES.md` |
|---|---|---|---|
| [`New/Reduction/MainInequality`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L69-L75) | "Earlier bounds for sums over primes by size against divisibility" | Pritsker, The Gelfond–Schnirelman method in prime number theory, 2005; Granville–Stark, ABC implies no Siegel zeros for L-functions of characters with negative discriminant, 2000; Bombieri, Counting points on curves over finite fields, Sém. Bourbaki 430, 1973; van Frankenhuijsen, The Riemann hypothesis for function fields over a finite field, 2008 | Pritsker, Granville–Stark, van Frankenhuijsen: "work found, no place given"; Bombieri: "place confirmed at second hand" ([179](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L179), [97](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L97), [241](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L241), [44](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L44)) |
| [`New/Reduction/Lattices/TwistedLattice`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L34-L38) | "Size-versus-divisibility bounds for a determinant are known in the literature." | Bost, Algebraic leaves of algebraic foliations over number fields, 2001; Laurent, Linear forms in two logarithms and interpolation determinants, 1994 | both "work found, no place given" ([50](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L50), [154](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L154)) |
| [`New/Reduction/Lattices/Heights`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean#L18-L22) | "The multiplier H, and so the bound at infinity, does not depend on ι, while y ι may; so each prime may use its own twist." | Gaudron, Pentes des fibrés vectoriels adéliques sur un corps global, 2006; Bombieri–Gubler, Heights in Diophantine Geometry, ch. 1, 2006 | Gaudron: "work found, no place given"; Bombieri–Gubler: "place confirmed at second hand" ([92](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L92), [45](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L45)) |
| `New/Reduction/Zeros/Criterion` ([index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L32)) | "The one-sided criterion for a zero-free half-plane" | M. Suzuki, On variants of Chebyshev's conjecture, arXiv 2411.07436, 2024; Montgomery–Vaughan, Multiplicative Number Theory I, §15.1–15.2, 2007; Landau, Über einen Satz von Tschebyschef, 1905 | file not part of the check |
| `New/Reduction/Zeros/PrimeError` ([index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L31)) | "A weighted prime-counting error term and its poles at zeros of L-functions" | Davenport, Multiplicative Number Theory | "work found, no place given" ([66](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L66)) |
| `New/UpperBound/ElementaryDivisors/RootLemma` ([index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L45)) | "Gauss filtrations, Stepanov's count and the root lemma" | Ghate–Jana 2025; Imai–Koskivirta 2021; Bombieri 1973 | file not part of the check |
| compact [`New/Heights/OneDeterminant`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L3-L10) | "Greedy covering with a logarithmic loss and size-versus-divisibility bounds for a determinant are known." | Wolsey, Greedy algorithm for the submodular set covering problem, 1982; Bost 2001; Laurent 1994 | compact list: [208](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/REFERENCES.md#L208), [44](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/REFERENCES.md#L44), [139](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/REFERENCES.md#L139) |
| compact [`New/Main`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L9-L13) | "Prime sums bounded by size against divisibility are known (Chebyshev-order bounds, conditional CM heights, curves over F_q)." | Pritsker; Granville–Stark; Bombieri; van Frankenhuijsen. A [second paragraph](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L15-L20), on the final statement, cites Bombieri 1973 again and Weil, Sur les courbes algébriques, 1948 | compact list: [161](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/REFERENCES.md#L161), [85](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/REFERENCES.md#L85), [209](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/REFERENCES.md#L209), Bombieri [39](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/REFERENCES.md#L39); no row for Weil 1948 |
| compact [`New/Endgame/OneSidedCriterion`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L4-L9) | "Localised one-sided bounds and sign changes for prime-sum errors are known." | Pintz, On the sign changes of π(x) − li(x), 1976–78; Kaczorowski, On sign-changes in the remainder-term of the prime-number formula, 1984 | both "not compared, no place given" ([160](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/REFERENCES.md#L160), [124](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/REFERENCES.md#L124)) |

[derived] Four remarks.

- "Gelfond–Schnirelman" occurs only as the title of Pritsker's paper. No work of Gelfond or of Schnirelman is cited.
- For Pritsker, Bost, Laurent and Gaudron the repository's own check found the work and confirmed no place. The attribution of the engine to them is an attribution of genre.
- The parenthesis of the compact `New/Main` glosses the three kinds of precedent: Chebyshev-order bounds (Pritsker), conditional CM heights (Granville–Stark), curves over `F_q` (Bombieri, van Frankenhuijsen).
- The one sentence that states the mechanism is in `Heights`: the bound at infinity does not depend on `ι`, so each prime may use its own twist. That is the index's phrase "A twist for each prime: the product formula for a Gram determinant, with sizes read untwisted and valuations twisted." [index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L17)

### 4.3 (b) The extrinsic integrality and the layer of Theorem C

[read] Structural notes.

- Glossary: "twisted lattice | `TwistedLattice`, `D.targetLattice` | maps from one space to inner product spaces with integral vectors, one map for each twist; the target forms with the chains `D.Θ`". "index, covolume | … at each ι one integral matrix, the same for all twists of modulus prime to ℓ, with determinant of valuation at most δ_ℓ, makes the lifts of the family integral (`TwistedLattice.integralVectors`); covolume: a bound for the logarithm of the Gram determinant of the untwisted lifts at every conjugate". [guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L43-L44)
- Glossary: "height bound | `HeightLe` | … Heights add in products and may be negative; for the constant family 1 the product formula gives c ≥ 0". [guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L42)
- Glossary: "denominator, regular | `Selmer.DenominatorLe`, `D.IsRegularFamily` | ℓ-adic size of the projections to the lifts of integral forms orthogonal to the false lifts (a congruence number); twists of modulus prime to ℓ whose j-th power makes it small for W_j → V_j and for the lifts from U(1) of the main pairs for j". [guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L68)
- Index: "`D.integral_forms_long` | `New/Determinant/Twist/LongForms` | Theorem C, the lower bound: covolume and twice the index together are at least about the main amount." [index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L18)
- Compact guide: "Short and long refer to the norms and the covolume of theta lifts." [compact guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/GUIDE.md#L9)

[read] Named precursors of the steps under Theorem C, from the column "related work". The steps that carry the two tight comparisons of §2.4 come first.

| step | file | related work |
|---|---|---|
| "The cost of one lift: a height bound for Z_j(1)/Z_j(ξ^j)" | `New/OneLift/LiftVolumeHeight` ([64](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L64)) | Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; X. Zhang, Special L-values and Selmer groups of Siegel modular forms of genus 2, 2018; Hida, Congruences of cusp forms and special values of their zeta functions, 1981 |
| "The first factors: P_V along W_j and W^add, integrality and size" | `New/OneLift/ComparisonOperator/FirstFactors` ([65](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L65)) | T. Yang, Theta liftings and Hecke L-functions, 1997; Böcherer–Schmidt, p-adic measures attached to Siegel modular forms, 2000; Harris–Li–Skinner, The Rallis inner product formula and p-adic L-functions, 2005 |
| "All data have regular families of m-fold twists" | `New/Congruences/FitTwistsExist` ([71](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L71)) | Prasanna, Integrality of a ratio of Petersson norms, 2006 (after Ribet, 1976; Wiles); Klosin, Congruences among modular forms on U(2,2) and the Bloch–Kato conjecture, 2009; Mazur–Rubin, Ranks of twists of elliptic curves, 2010 |
| "The defect of the dual of a summand at a place above ℓ" | `New/Congruences/LocalLoss/CrystallineDefect` ([81](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L81)) | none listed |
| "Main summand conditions on Hodge–Tate jumps and existence of main summands for Hecke eigensystems" | `New/Congruences/GaloisRepresentations/RowsFromEigensystems` ([72](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L72)) | Rallis, Langlands' functoriality and the Weil representation, 1982; Khare–Larsen–Savin, Functoriality and the inverse Galois problem, 2008; Arias-de-Reyna–Dieulefait–Shin–Wiese, Compatible systems of symplectic Galois representations III, 2015 |
| "Heights of ratios of twisted to untwisted Hecke values via rank-one theta lifts" | `New/OneLift/HeckeValues/TwistedValueHeights` ([70](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L70)) | Prasanna 2006; Coates–Liang–Sujatha, Tate–Shafarevich group for elliptic curves with CM II, 2010 (after Katz, 1977); Y.-S. Lee, Hida family of theta lift from U(1) to definite U(2), 2024 |
| "The first factors and the gluing maps" | `New/OneLift/ComparisonOperator/GluingMaps` ([68](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L68)) | Böcherer–Dummigan–Schulze-Pillot 2012; Y.-S. Lee 2024; Prasanna 2006 |
| "Constants, trace relations, lattices and local defects for Ribet's method" | `New/Congruences/FirstOrder/TraceRelations` ([75](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L75)) | Sweeting, Bloch–Kato conjecture for four-dimensional symplectic representations, 2025; Chang–Diamond, Extensions of rank one (φ,Γ)-modules, 2011; T. Liu, Torsion p-adic Galois representations and a conjecture of Fontaine, 2007 |
| "Ribet's element for conjugate self-dual representations" | `New/Congruences/FirstOrder/RibetElement` ([76](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L76)) | Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's method for GL2, 2023; Bellaïche–Chenevier, Families of Galois representations and Selmer groups, 2009; Urban, Selmer groups and the Eisenstein–Klingen ideal, 2001 |
| "The bound for denominators" | `New/Congruences/FirstOrder/DenominatorBound` ([77](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L77)) | Dasgupta–Kakde–Silliman–Wang 2023; Dotto–Thorne, Modularity of residually reducible representations of rank 2, 2026; Martin–Wakatsuki, Mass formulas and Eisenstein congruences in higher rank, 2024 |
| "The descent", "The twisting theorem" | `New/Congruences/Selmer/Descent`, `TwistingTheorem` ([78](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L78), [80](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L80)) | Fakhruddin–Khare–Patrikis, Relative deformation theory, relative Selmer groups, and lifting irreducible Galois representations, 2021; Mazur–Rubin, Diophantine stability, 2018; Darmon–Diamond–Taylor 1995; Kriz–Nordentoft, Horizontal p-adic L-functions, 2023; Hida, Non-vanishing modulo p of Hecke L-values, 2004 |
| "Taylor–Wiles places in a triangle for the even classes, with prescribed Frobenii" | `New/Congruences/FirstOrder/TrianglePrimes` ([73](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L73)) | Gras–Munnier, Extensions cycliques T-totalement ramifiées, 1998; Hajir–Maire–Ramakrishna, Tame Z/pZ-extensions with prescribed ramification, 2022; Taylor–Wiles, Ring-theoretic properties of certain Hecke algebras, 1995; Darmon–Diamond–Taylor, Fermat's Last Theorem (2.19), 1995; Dotto–Thorne, Residually reducible representations of rank 2, 2026 |
| "Norms along the chain of theta lifts and injectivity of ι_ϑ" | `New/Determinant/Chain/ChainNorms` ([62](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L62)) | Gan–Qiu–Takeda, Regularized Siegel–Weil formula and Rallis inner product formula (Thm 1.3), 2014; Bruinier–Funke, Injectivity of the Kudla–Millson lift, 2010; He, Compositions of theta correspondences, 2005 |
| "One explicit integer bounding the length of the odd cocycle module of a CM field at every prime ℓ" | `Lib/Cyclotomic/OddSha` ([95](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L95)) | Mazur–Wiles, Class fields of abelian extensions of Q, 1984; Greither, Ann. Inst. Fourier 42 (1992), Thm 3.2 |
| "Upper bound on trivialised Galois cocycles, replacing Greenberg–Wiles, without local duality" | `Lib/ClassField/GreenbergWiles/CocycleCounts` ([94](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L94)) | none listed |

[derived] Two observations.

- The index gives no related work for the defect of the dual, the step that produces `defectBound` and with it the comparison (B1). The same holds for "Few low jumps: length lost to depth and a submodule cupping to zero", for "Numerical inequalities between the parameters of the data", the file of (B3), and for the cocycle bound "replacing Greenberg–Wiles". [84](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L84) · [44](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L44)
- The citations of `LiftVolumeHeight`, `TwistedValueHeights` and of most files under `New/Congruences` were not part of the check of `REFERENCES.md`. [list](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L243-L245) · [`TwistedValueHeights`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L349) · [`LiftVolumeHeight`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L350)

### 4.4 (c) `Lib/PadicHodge/Kisin`

[read] The index rows:

- "Kisin lattice (Breuil–Kisin module) of a crystalline lattice | `Lib/PadicHodge/Kisin/PeriodMatrixFrame`", with further files that include `New/Congruences/Lifting/ExponentLattices`, `New/Congruences/Lifting/HodgeExpansion` and the other files of `Kisin/`. [295](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L295)
- "Hodge–Tate weights of Kisin modules | `Lib/PadicHodge/Kisin/Modules` | `Lib/PadicHodge/Kisin/FrameTheorem` | L. Berger, Limites de représentations cristallines, Compositio Math. 140 (2004), 1473–1498, §III; N. Wach, Représentations p-adiques potentiellement cristallines, Bull. SMF 124 (1996), 375–400". [296](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L296)
- "Dwork's trick, giving an integral crystalline comparison with a uniform denominator | `Lib/PadicHodge/RadiusLemma`", sources Kisin 2006, Lemma 1.2.6; Kisin 2008, Lemma 2.2; Bhatt–Scholze 2023, proof of Thm 5.6. [292](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L292)
- "Bloch–Kato finite local condition, rank formula | `Lib/PadicHodge/BlochKato` | `New/Congruences/LocalLoss/CrystallineDefect`, …", sources Bloch–Kato 1990, Prop. 3.8, Cor. 3.8.4; Bellaïche 2009, Prop. 2.8, Thm 2.1. [291](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L291)
- "Limits of crystalline representations with bounded weights are crystalline | `Lib/PadicHodge/Limit/TraceLimit`", sources T. Liu 2007; Berger 2004; Wake–Wang-Erickson 2019. [297](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L297)

[read] What the heads of the files claim.

- `PeriodMatrixFrame`: "Known result: Kisin lattice (Breuil–Kisin module) of a crystalline lattice. Only existence is proved here, of a frame over A_inf with a Frobenius matrix over S, which spans the crystalline periods up to powers of E. Finite height is not stated, and there is no equivalence of categories. The proof works directly by linear retractions onto the Breuil–Kisin ring, without slope theory or étale φ-modules. Source: M. Kisin, Crystalline representations and F-crystals, Progr. Math. 253 (2006), 459–496; Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, Publ. IHÉS 128 (2018), 4.26–4.34; Cais–Liu, On F-crystalline representations, Doc. Math. 21 (2016)." [head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean#L30-L38)
- `FrameTheorem`: "This is a substitute, in the form needed here, for part of Kisin's theorem on the module of a crystalline lattice (Kisin 2006; Bhatt–Morrow–Scholze 2018). The inclusion `E^n N ⊆ S φ N` and an equivalence of categories are not stated." [head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/FrameTheorem.lean#L45-L47)
- `Modules`: "This is the analogue, for the Kisin module of one Kummer chart inside A_inf, of the statements on Wach modules in the literature. This file proves only the bounds on the weights, not that the Galois action is trivial modulo the variable. It holds per unramified embedding of the coefficients, and it gives only upper bounds by the multiplicity of each jump." [head](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Modules.lean#L46-L55)
- Guide: "`Lib` proves parts of several standard theories, often in a weaker form that suffices here and with its own definitions. … Kisin modules, `Lift.KummerChart.JumpLattice.frame_theorem`". And: "The folder `New/Congruences/Lifting` is p-adic Hodge theory". [guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L30) · [glossary](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L54)

[read] States in `REFERENCES.md`: "Kisin 2006; Bhatt-Morrow-Scholze 2018 | work found, no place given | `Lib/PadicHodge/Kisin/FrameTheorem`"; Kisin 2006 and Kisin 2008 "compared, place confirmed", for `Lib/PadicHodge/RadiusLemma` only; `Kisin/Modules` (starred) and `Kisin/PeriodMatrixFrame` are among the files whose citations were not checked. [141–143](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L141-L143) · [301–302](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md#L301-L302)

[computed] **Where the layer sits.** `New/Congruences/Lifting/ExponentLattices` is the only file of `New` that imports a `Kisin` file. The shortest import chains:

- `New.Congruences.FitTwistsExist → FirstOrder.DenominatorBound → FirstOrder.RibetElement → FirstOrder.TraceRelations → LocalLoss.CrystallineDefect`;
- `LocalLoss.CrystallineDefect → LocalLoss.CrystallineCocycles → Lifting.CupOrthogonalityBounds → Lifting.TameCharts → Lifting.CupProductBound → Lifting.HodgeExpansion → Lifting.ExponentLattices → Lib.PadicHodge.Kisin.FrameTheorem`.

`New.Reduction.ShortAndEnough`, the file of Theorems A and B, has no import chain to `Kisin`. [derived] So by imports the Kisin layer lies below the comparison (B1) and nowhere near the upper bound. This agrees with Wave 7, which found "a bounded loss above `ℓ` in a Selmer bound" as one of its two consumers ([Row 4](../wave-07/november_grh_deep_anatomy_fable.md#L14)), and it names the place where that loss meets the scales. An import chain bounds dependence from above only.

[computed] In the compact edition the corresponding files are `Lib/PadicHodge/WachKisin/` (9 files) and `WachGamma/` (3 files), reached from `New.Selmer.FitTwistsExist` through `New.Lift.ExponentLattices`. Its references keep the same sources: "Kisin 2006; Bhatt-Morrow-Scholze 2018" for `Lib/PadicHodge/WachKisin/PeriodMatrixFrame`. [compact references](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/REFERENCES.md#L129-L131)

### 4.5 (d) Extensions beyond abelian CM and Dirichlet `L`-functions

- [computed] **Search of the documents.** I searched the 13 documents of the archive, the 11 Markdown files and the 2 `NOTICE` files, for 19 terms: `Artin`, `non-abelian`, `beyond`, `generalis` or `generaliz`, `extends to`, `extension to`, `Dedekind zeta`, `automorphic L`, `Selberg class`, `higher rank`, `future`, `conjectur`, `Extended Riemann`, `ERH`, `Hecke L-function`, `all number fields`, `Rankin`, `elliptic curve`, `modular form`. There are 140 hits. Every hit is the repository's own title or statement of scope, the name of a library result, or the title of a cited work. Eight terms have no hit: `non-abelian`, `extends to`, `extension to`, `Selberg class`, `future`, `Extended Riemann`, `ERH`, `all number fields`. The one hit of `Dedekind zeta` is a known result: "The Dedekind zeta function of a quadratic field is the product of the Riemann zeta function and the L-function of its character, and the sum of the zeta functions of its ideal classes". [index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L166)
- [computed] **Search of the sources.** In the 1,601 `.lean` files of the two editions six of these terms have no hit: `non-abelian`, `Selberg class`, `future`, `Extended Riemann`, `ERH`, `all number fields`. `automorphic L` and `higher rank` occur only in titles of cited works. `extends to` and `extension to` have 122 hits, which I did not read one by one. A narrower search for these phrases before a general object (all, any, every, other, general, number, higher, Artin, automorphic, Hecke) has one true hit, a proof comment about homogeneity.
- [derived] So no document of the archive states or suggests an extension, and the searches found no such statement in the sources.
- [read] The scope is stated once and narrowly: "GRH for Dirichlet L-functions"; "All moduli N ≥ 1 and all characters are covered, primitive or not." [root README](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/README.md#L1) · [scope](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/README.md#L22)
- [read] The background was cut to this proof: "Galois representations match the Hecke polynomials for most Frobenii only, up to each η > 0 (`GaloisRep.Attached`), local polynomials only kill and need not be characteristic, and no Weil–Deligne representation is built." [guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L30)
- [read] Where the residue class enters: "E = K(ζ), K = ℚ(√−d); tops are the infinite places ≡ 1 mod N₀; ζ has order N₁". [compact guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/GUIDE.md#L17) [inferred] The class of a prime acts on the infinite places of an abelian field, and the object bounded has a transform with poles only at zeros of `L(s, ψ)` and `L(s, ψχ_K)`. Both are abelian features. This repeats the reading of Wave 7 and adds no evidence for a non-abelian encoding.
- [read, note] The only hint of an extension is outside the archive: "In fact, the method easily extends much further, resolving the so-called Generalized Riemann Hypothesis, and I expect, with more time, the Extended Riemann Hypothesis too." The note gives no argument, and the repository proves the case of Dirichlet characters only.

### 4.6 The upstream note

[read, note] The note is a four-page announcement in the first person. It contains no proof: "I decided to only present Lean." What follows are its mathematical statements; remarks on circumstances and the acknowledgements are left out.

- Descent of the method: "In Stepanov's argument resolving Riemann over function fields one uses a divisor involving multiplicity. This argument is a descendant of Stepanov's, but multiplicity is hard to find over the integers, corresponding to something like differentiating whole numbers. The simple, new, Fourier-analytic ideas in the toy setting led us to examine chaining theta lifts".
- The chain length: "for the von Mangoldt sum of length X, Claude's suggested length of chain of theta lifts, in view of each mimicking multiplicity, was √X. (And yet, what else could it be?)"
- The timeline of twenty items. In its words: (1) "Stepanov determinant." (2) "D^p ≡ 0 on a CM curve for p inert in K, D the invariant derivation", with a divisibility of `D^a θ(0) / Ω^a` by a power of `p` of exponent `a/p + a/p³ + ⋯ − O(log a)`. (3) "qN = M^k + R", with `R` of square-root quality "by iterating Parseval k times" (its footnote 3). (4) "W(1_S) ≥ 0 via a determinant, interpret as Stepanov with multiplicity one again; bootstrap". (5) the switch to the weighted von Mangoldt sum; "Guinand-Weil had the sign". (6) "W(1_{(0,1]} + (∼X^η) · 1_{(0,1/X]}) ≥ 0 gives > 1 − η." (7) "Determinants for W(·)'s containing the desired periods, indeed GGP periods". (8) "Iterated theta lifts U(X₀) → U(X₁) → ⋯ → U(X_m) between totally definite unitary groups, π ↦ π ⊞ μ_j[t], wins multiplicity m. Time to take m like √X". (9) "Norms of the lifts and level and cancellation of order-m terms with proven divisibility via Chowla-Selberg, Weyl, and Siegel mass." (10) "Sufficient lower bound on divisibility of the m-fold iterated lift." (11) "Iwasawa tower via analogy to pigeonhole on F_{q^n}/F_q." (12) "Seesaw: the period of the iterated lift is a Bessel period independent of the Hecke characters, Rallis." (13) "Bost slope inequality." (14) "precise computation of the "cost" of each lift, showing that one would stop at 2/3 a priori, attempt to get a main term and transfer constant to a function field or kill via twisting, need for "division"." (15) "Glue together an integral structure across Hecke characters for a "gcd" i.e. extra averaging." (16) "Relative trace formula", reduced "via Cauchy-Schwartz to a bound on the norm of a suitably projected Poincaré series, approximate orthogonality of the columns of the integral structure." (17) "for the classes in H¹(o_E[1/ℓ], ℚ_ℓ/ℤ_ℓ(−e)) that we couldn't kill by twisting, fight for a significant weakening of Vandiver." (18) "computation of covolumes, theta series' index, congruences between lifts and forms." (19) "precise choice of the Iwasawa tower, specifically using Behrend", with the footnote "This is the sort of trick that intuitively to me is obviously going to be unnecessary." (20) "GRH."
- The items are dated in the form month/day/year, from 10/6/26 to 11/16/26, and are not listed in order of date. Items 1, 4, 11 and 13 carry the earliest date. Items 8, 9, 10, 12, 14, 15, 17 and 18 are dated 11/15/26, and item 20 is dated 11/16/26.

[inferred] Correspondences with the repository, by content. None is stated in the note.

| note | repository |
|---|---|
| (8), chain length `√X` | `m_mem`; "the saving x^(-1/2) is 1/m" |
| (9), cancellation with Chowla–Selberg, Weyl, Siegel mass | the cancellations listed in the head of `MainInequality`; `Lib/CM/ChowlaSelberg` |
| (12), seesaw and Bessel period | `New/UpperBound/Seesaw`, `New/Spanning/Bessel` |
| (13), Bost slope inequality | the citation of Bost in `TwistedLattice`; `covolume_add_index_nonneg` |
| (14), cost of each lift, twisting, "division" | "The cost of one lift" (`LiftVolumeHeight`); a twist for each prime; §2.4 and §2.8 |
| (15), integral structure glued across Hecke characters | integrality of a target form through all allowed twists (`integralVectors`) |
| (16), projected Poincaré series | Theorems A and B (`normalizedPoincare`, `enough_forms`) |
| (17), weakening of Vandiver | `Lib/Cyclotomic/OddSha`: "One explicit integer bounding the length of the odd cocycle module of a CM field at every prime ℓ" |
| (18), covolumes, index, congruences | Theorem C; `IndexLe`; `New/Congruences` |
| (19), Behrend | "Behrend's construction for several equations at once" in `New/Reduction/Data/Existence` |

[cancellations](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L40-L55) · [`OddSha`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L95) · [Behrend](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md#L118)

[read, note] The note does not mention `p`-adic Hodge theory, Kisin modules or the value `2√X`.

## 5. What this changes in the Wave 7 anatomy and in the wiki

Suggestions only; no existing file was edited. The wiki lines are those of the state after Pass v10.

**Wave 7 report.**

- **§7.3**, last sentence ([lines 571–575](../wave-07/november_grh_deep_anatomy_fable.md#L571-L575)). Replace "I did not determine which inequality between the scales prevents `m` from exceeding `2√x`" by: `m ≤ 2√x` is the field `m_mem`, filled with the least power of `2` above `√x`; two comparisons inside Theorem C, (B1) and (B4) of §2.4 here, hold exactly as long as `C · m² ≤ x · log² b`.
- **§10**, "Not determined: Why `m ≤ 2√x`" and "Not read" ([lines 661–662](../wave-07/november_grh_deep_anatomy_fable.md#L661-L662)). Both are settled by this report. The other two items of "Not determined" stand.
- **§9**, "the carrying matrix of the index must not depend on the twist" ([line 627](../wave-07/november_grh_deep_anatomy_fable.md#L627)) and "with one carrying matrix for all twists" ([line 649](../wave-07/november_grh_deep_anatomy_fable.md#L649)). This is true of `TwistedLattice.IndexLe` in the readable edition. The compact `Data.IndexLe` lets the matrix depend on the twist, and its Theorem C needs no more (§3.6). The import boundary should ask for extrinsic integrality through the allowed twists and for a loss that is uniform in the twist.
- **Finding 3** ([line 22](../wave-07/november_grh_deep_anatomy_fable.md#L22)). Add the compact figures: by its guide's grouping the folders of Theorem C hold 10,830 of the 24,850 code lines of `New`, and the lattice layer is 2 files and 226 lines.

**Wiki.**

- **Page 10, B07** ([entry](../../wiki/pages/10-verified-building-blocks.md#b07-november-grh-engine-primitives)) and **page 08, row `targetLattice`** ([table](../../wiki/pages/08-josebrox-repo-audit.md#pinned-audit-and-source-anatomy)). The sentences "One carrying matrix at $\iota$ must work for every twist of level prime to $\ell$" and "At each $\iota$ one matrix carries the family for every allowed twist" describe the readable definition. Add: in the compact edition the matrix may depend on the twist, and Theorem C is proved from that weaker index.
- **Page 08, row C.** After "`LocalLoss` feeds crystalline loss through `defectBound` into `denominatorBudget`", add: this is one of the two comparisons that tie in `m`, `4·10⁶·e¹⁸⁰ · m² ≤ x · log² b`; the other is the archimedean size of the comparison operator.
- **Page 08, row D.** After "with $\sqrt{x}\le m\le2\sqrt{x}$", add: the interval is a field of the data, filled with the least power of `2` above `√x`. The proof would tolerate `m` up to about `√x · log b / C`. The saving `1/m` stops there because one lift costs `f m b · polylog(b)` against a budget `f a · polylog(b) / m`.
- **Page 10, B163** ([entry](../../wiki/pages/10-verified-building-blocks.md#b163-the-november-target-lattice-and-its-prime-gains)). After "`LocalLoss` enters the denominator budget there", the same addition as for row C.
- **Page 09, row "Definitional gap · Reading K′"** ([Wave 8 questions](../../wiki/pages/09-open-problems-queue.md#wave-8-questions)). The requirement "with one carrying matrix at each place valid for every allowed twist" can be weakened: a carrying matrix for every place and every allowed twist, with a loss that does not depend on the twist.
- **Page 09, the line that queues this follow-up, and page 12, row "Fable · `72fead10`"** ([intake](../../wiki/pages/12-stage-b-plan-review.md#wave-8-intake-for-pass-v11)). Both questions are answered here.
- **Anchors to add.** [`m_mem`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L113-L114) · [the outlet](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L419-L422) · [(B1)](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FitTwistsExist.lean#L248-L255) · [(B4)](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean#L762-L765) · [`defectBound`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/LocalLoss/Basic.lean#L122-L126) · [the count of low jumps](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/GaloisRepresentations/RowsFromEigensystems.lean#L117-L127) · [first factors](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/ComparisonOperator/FirstFactors.lean#L150-L167) · [compact `IndexLe`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L128-L132) · [`one_determinant`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L124-L136)

**Brief W8-03**, Target 2 ([lines 35–46](web_ui_prompts/prompt_w8_03_6pro_11a1_ordinary_height1_blindness_and_sqrt_barrier.md#L35-L46)). Five facts of this read qualify it.

- Its heuristic is `(m/k) · b ≲ f a log³ b / (m k)`, hence `m² ≲ f x log³ b`. This omits the factor `4f` of `localDefectBound` and one `log b` from the sum over the primes. The comparison in the source is `4·10⁶·e¹⁸⁰ · f (m/k) b log b ≤ f a log³ b / (m k)`, that is `C · m² ≤ x · log² b`. With the factor `f ≥ x¹¹` left on the right, as the brief writes it, nothing would bind near `√x`.
- The rank-leakage term is no constraint on `m`. The readable edition removes it by a sign, and the compact one bounds it by `4 x⁹⁹` per dimension (§2.7, §3.8).
- A second comparison ties at the same order: the archimedean one, (B4).
- The "Exact Scale-Barrier Theorem" `m² ≤ C x`, asked for among its Lean deliverables ([lines 63–64](web_ui_prompts/prompt_w8_03_6pro_11a1_ordinary_height1_blindness_and_sqrt_barrier.md#L63-L64)), is not what the source's inequalities give. A feasible tuple satisfies `C · m² ≤ x · log² b`, with `log b` free up to `x^(1/100)`. What is true is that the resulting bound `log⁶ b / m` never falls below `C · log⁵ b / √x` (§2.8).
- Its analytic wall, that a one-sided bound `R(x) ≤ C x^(−1/2−η)` is unconditionally false, follows from the formalised Landau lemma only under a sign condition on the real axis. Granting the repository's theorem, that condition is `n(1/2) ≥ 0` at the central point (§2.9). [open]

**Any transfer of the engine.** A candidate should be asked for its cost per unit of multiplicity. November reaches the exponent `1/2` because that cost is linear in the multiplicity. [inferred] A cost that is quadratic in the multiplicity would stop at `2/3` (§2.8).

## 6. Limits of this pass

- **No build.** Statements, docstrings, comments and the linked proof lines only. Where a conclusion depends on the exact hypothesis I quote the statement.
- **Hand derivations** are not kernel-checked: the translations of the comparisons into bounds on `m` (§2.4 to §2.6), the exponents and slacks of the table in §2.4, the leading terms of `h_scale`, the trade-off of §2.8 and the cross-check of §2.9.
- **Search coverage** for Part 1 is stated in §2.10. Seventy-nine calls with hidden goals were not expanded, and `HasDeepLevelSizes` was not.
- **Sharpness.** (B1) and (B4) are statements of upper bounds. I showed that their degree in `m` is the degree of what the proofs count: the low Hodge–Tate jumps in (B1), the first factors in (B4). I did not size the count of frames in (B4), and I did not show that either bound is attained. [open]
- **§2.9** depends on the classical zero count, which is not in the repository, and on the sign `n(1/2) ≥ 0`, which is [open].
- **Compact edition.** I read its guide, its README, the head and the spine of `New/Main`, the data structure, the files of `Endgame` and `Heights`, and the declarations linked in §3. I did not read its proofs otherwise. The compact form of (B4) is [inferred]. The equivalence of the two sparse conditions, and of the two index conditions, is [open].
- **Line counts** come from my own comment stripper. They agree with the three figures that the documents give.
- **`REFERENCES.md`.** I report the states that the repository assigns. I compared no citation with its source.
- **Upstream note.** Read in full, as extracted text and as page images for pages 3 and 4. It is outside the pin and may change. The Lean archive that it points to was not fetched, so nothing here compares the rewriting with the original proof.
- **Correspondences** of §4.6 are [inferred] from content.
- **Wiki.** The wiki sentences quoted in §5 are those of the working tree after Pass v10. Pages are linked at headings, and rows are named in the text.
