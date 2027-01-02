# C1 specification check — `finite-swap-rank-crossing-budgets`

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

**Verdict: `Frozen.Statement` says what CLAIM.md says.** The five items of CLAIM.md are the five conjuncts of the Statement, in the same order, with the same hypotheses, constants and quantifiers. I found no weaker reading and no narrower one.

How this was checked:

- I read the five packet files as text and compared them clause by clause. Nothing outside the packet directory was read, and nothing in it was executed or changed.
- I transliterated the Lean definitions into Python and exercised them on finite models: `verify_spec.py`, 199 explicit checks, all pass, exit status 0, log in `verify_spec.log`.
- Lean and Lake were not run, as instructed. Two things are therefore taken from the packet and not re-established here: that `Frozen.lean` elaborates to what `TYPES.txt` prints, and that `adapter : Statement → Consumer` compiles.

## 1. Item by item

| CLAIM.md | `Frozen.Statement` (as printed in TYPES.txt) | Comparison |
|---|---|---|
| 1. For every field `K : Type`, every `m ≥ 1` and every `B`: if `rank(cut₂ B) ≤ 1` then `rank(I − B) ≥ choose(m, 2)` | `∀ (K : Type) [Field K] (m : ℕ) (B : Tensor K m), Hyp B → m.choose 2 ≤ Matrix.rank (1 - B)`, with `Hyp B := 1 ≤ m ∧ Matrix.rank (cut₂ B) ≤ 1` | Same. Lean lets `m` range over all of ℕ, but `Hyp` carries `1 ≤ m`, so the two agree at every `m`: CLAIM is silent at `m = 0` and Lean is vacuous there. |
| 2. The Bool identity over ℤ | The same formula, character for character; `bit` and `delta` are ℤ-valued | Same. |
| 3. `Crosses Bool Bool 1 1` holds over ℤ | `Crosses Bool Bool 1 1`, where `Crosses ι κ p q := CrossesOver ℤ ι κ p q` | Same. |
| 4. For every field `K : Type`: `CrossesOver K (Fin 3) (Fin 3) 2 1` is false; `swap K 3` satisfies the rank hypothesis; `rank(I − swap K 3) = 3` | `∀ (K : Type) [Field K], ¬CrossesOver K (Fin 3) (Fin 3) 2 1 ∧ Hyp (swap K 3) ∧ Matrix.rank (1 - swap K 3) = 3` | Same. The `¬` covers the crossing predicate only, and one `∀ K` covers all three bullets, as in CLAIM. |
| 5. `Crosses (Fin 3) (Fin 3) 2 1` is false over ℤ | `¬Crosses (Fin 3) (Fin 3) 2 1` | Same. |

The Statement source in `Frozen.lean` and its `#print` in `TYPES.txt` agree token for token once the namespace prefix, whitespace, parentheses, `.rank` dot-notation and the instance binder name are normalised (check A6). `Statement` and `Consumer` are closed propositions: neither has parameters, so no auto-bound variable slipped in.

## 2. What the definitions unfold to

| Lean | Unfolds to | CLAIM.md wording | Match |
|---|---|---|---|
| `Tensor K m` | `Matrix (Fin m × Fin m) (Fin m × Fin m) K` | matrix with rows `(i, j)` and columns `(i', j')` | yes |
| `cut₂ B` | `(cut₂ B) (i, j') (i', j) = B (i, j) (i', j')` | realigned matrix with rows `(i, j')` and columns `(i', j)` | yes |
| `Hyp B` | `1 ≤ m ∧ rank(cut₂ B) ≤ 1` | "`m ≥ 1` and `rank(cut₂ B) ≤ 1`" | yes |
| `swap K m` | entry `((i, j), (i', j'))` is `[i = j'] · [i' = j]` | "the swap tensor" | yes: it sends `x_ij` to `x_ji` (check E1) |
| `1 - B` | identity matrix minus `B`, entrywise in `K` | `I − B` | yes |
| `Matrix.rank A` | `finrank` of the range of `A.mulVecLin` | rank | yes |
| `m.choose 2` | `Nat.choose m 2` | `choose(m, 2)` | yes |
| `CrossesOver R ι κ p q` | `∃ a b : ι → κ → Fin p → R, ∃ c d : ι → κ → Fin q → R, ∀ i i' j j', [i = i' ∧ j = j'] = ∑ k, a i j k * b i' j' k + ∑ k, c i j' k * d i' j k` | the crossing predicate | yes: upstream lines 14–19 with ℤ replaced by `R` (check A4) |
| `Crosses` | `CrossesOver ℤ` | the integral crossing predicate | yes |
| `bit i`, `delta i j` | `if i then 1 else 0`, `if i = j then 1 else 0`, both in ℤ | as named | yes |

Each row was read off both the source line in `Frozen.lean` and its `#print` in `TYPES.txt` (check A8).

The second summand of the crossing predicate, `c i j' k * d i' j k`, is an outer product on exactly the cut that `cut₂` exposes. So `Hyp` (rank at most 1 on that cut) is the matrix form of "one term on cut 2", which is how the adapter uses it.

`Frozen.lean` contains no `variable`, `instance`, `notation`, `macro`, `attribute`, `set_option`, `sorry` or `axiom` (check A3). Its only `open` is `open scoped Classical in` before `Route.identity`. It has no invisible or look-alike characters: the only non-ASCII letters are ι, κ, α, ℕ, ℤ, ℚ and ℝ (check A2). Each of its 23 names is declared once.

## 3. Attacks

- **Casts.** The Statement has none. `TYPES.txt` prints no coercion arrow in `Statement` or in `CrossesOver`, so the indicator literals `1` and `0` live in `R`, not in ℕ. The only casts in the file are in the Consumer: ℤ → `K` inside `Route.half`, and the floors `⌊Real.exp ·⌋₊`. The adapter casts to ℚ, where the cast is injective.
- **Truncated subtraction and division.** There is no ℕ subtraction or division in the Statement. `bit i - bit j` is in ℤ, where the value −1 really occurs: with truncated subtraction the identity would fail on 3 of the 16 quadruples (check C1), so the ℤ typing matters and is present. `1 - B` is subtraction of matrices over a field. `m.choose 2` is `Nat.choose`; the formula `n * (n - 1) / 2` that `TYPES.txt` quotes from `Nat.choose_two_right` is exact for every `n`, including 0 (check B3).
- **Quantifier order.** Conjunct 1 is `∀ K, ∀ m, ∀ B`. In `CrossesOver` the tables `a b c d` are chosen before the indices `i i' j j'`, as upstream. The two negated crossings therefore deny the strong ∃∀ form, which is the meaningful claim; with the order reversed they would be trivially false.
- **Implicit class assumptions.** Only `[Field K]`, bound by the same `∀` as `K`. `K` carries no `Fintype`, `DecidableEq`, `CharZero` or characteristic assumption. `CrossesOver` asks for `[CommRing R]`, which `Field K` supplies. Decidability inside `CrossesOver` and `Route.identity` is classical, which does not change the value of an `if`.
- **Universe.** `K : Type`, which is what CLAIM.md says ("of type `Type`"). `Bool`, `Fin 3` and `Fin m` live in `Type`, so restricting `Crosses` to `Type` indices costs nothing here.
- **Uniformity of constants.** Every constant is an explicit numeral or `m.choose 2`. None is existentially quantified, so none can depend on `K` or `B`.
- **Vacuous hypotheses.** `Hyp` is satisfiable for every field and every `m ≥ 1`: `0`, `swap`, and every `B (i,j) (i',j') = U i j' * V i' j`. Over GF(2) at `m = 2` that is 226 of the 65,536 matrices. The conclusion is not automatic either: the excluded case violates it. `1 ≤ m` is idle, since at `m = 0` the conclusion reads `0 ≤ rank`; CLAIM.md has the same idle hypothesis.
- **Definitions that unfold to something else.** None; see §2. The three given controls also pin the definitions down (§4, mutation table).
- **Consumer not really fed.** It is fed; see §5. Two conjuncts are not consumed, which I record in §7 as an observation, not as a gap.

## 4. Controls and instances

| Case | Lean | Computed |
|---|---|---|
| Satisfier | `NontrivialCase good ∧ Hyp good`, `good = swap (ZMod 2) 3` | `2 ≤ 3`. Entry `((0,1),(1,0))` is 1 in `good` and 0 in both `0` and `1`. `cut₂ good = d dᵀ` with `d r = [r.1 = r.2]`, rank 1. The conclusion holds with equality in characteristic 2: `rank(1 − good) = 3 = choose(3, 2)`. |
| Excluded | `¬ Hyp bad`, `bad = 1` | `cut₂ 1 = 1`, rank 9 > 1. Also `rank(1 − bad) = 0 < 3`, so the excluded case is a real counterexample to the bound without `Hyp`. |
| Boundary | `Hyp (swap ℚ 1) ∧ rank(1 − swap ℚ 1) = choose 1 2` | `swap ℚ 1 = [1]`, `rank(cut₂) = 1`, `rank(1 − swap) = 0 = choose(1, 2)`. |
| Own instance | — | `K = GF(4)`, `m = 3`, `U = [[1,ω,0],[0,1,ω],[1,0,1]]`, `B (i,j) (i',j') = U i j' * (U⁻ᵀ) i' j`. `B` is not `0`, `1` or `swap`, and `rank(B) = 9`. `rank(cut₂ B) = 1`, so `Hyp B`. `rank(1 − B) = 3 = choose(3, 2)`. |
| Own excluded | — | Over ℚ, `m = 3`, `B = 1 − E` with `E` the single diagonal unit at `(0,0)`: `rank(1 − B) = 1 < 3` and `rank(cut₂ B) = 8`, so `Hyp` rejects it. |

More instances of my own: over ℚ at `m = 2` with `U = [[1,2],[3,4]]`, `V = [[0,1],[1,1]]` the rank is 4 ≥ 1; over GF(7) at `m = 4`, `3·swap` gives 16 and `−swap` gives 10, both ≥ 6.

The given controls separate the frozen definitions from the natural wrong ones:

| If the file had instead… | Which control would break |
|---|---|
| `cut₂ B = B` (cut 1) | `satisfier`: `rank(good) = 9` |
| `cut₂` realigning to rows `(i, i')`, columns `(j, j')` | `excluded`: the identity would have rank 1 there, and conjunct 1 would be false |
| `1` meaning the all-ones matrix | `excluded`: that matrix has rank 1 under `cut₂` |
| `swap` with `r.1 = s.1` and `r.2 = s.2` | `satisfier`: it would equal `1` |
| `choose(m+1, 2)` in place of `choose(m, 2)` | `boundary` (0 vs 1) and conjunct 4 (3 vs 6) |

The transpose of `cut₂`, the only other way to read "rows `(i, j')`, columns `(i', j)`", has the same rank, so `Hyp` does not depend on that choice.

## 5. Consumer

**Wording.** The Lean `Consumer` is the three bullets of CLAIM.md: every formula quoted there occurs in it, and its `#print` matches the source (checks A6, A7). Its `∀ K` ranges over `K : Type`; upstream declares `K : Type` as well (`variable {P Q K L M : Type}`), so nothing is narrowed.

**Transcription.** `CrossesOver` is `refs/CrossingDefs.lean` lines 14–19 with ℤ replaced by `R`; `Crosses` instantiates it at ℤ. `Route.side`, `Plate`, `identity` and `half` equal `refs/Route.lean` lines 25–26, 33, 35–36 and 96–98, up to `Sort*` → `Type`, an explicit binder list and `noncomputable`. `Route.Split` is the two-plate identity that upstream `routed` proves at lines 155–164, and `estimate` at 203–208 takes the same input. The cited line ranges are accurate (checks A4, A5).

**Feed.** `adapter` destructures the Statement as `⟨bound, _, yes, _, no⟩`:

| Consumer part | Comes from |
|---|---|
| `Crosses Bool Bool ⌊exp 0⌋₊ ⌊exp 0⌋₊` | conjunct 3 |
| `∀ K, Route.Split Bool Bool K ⌊exp 0⌋₊ ⌊exp 0⌋₊` | conjunct 3, cast to `K` |
| `¬ Crosses (Fin 3) (Fin 3) ⌊exp (log 2)⌋₊ ⌊exp 0⌋₊` | conjunct 5 |
| the `choose(m, 2) ≤ ⌊exp p⌋₊` bound | conjunct 1 at `K = ℚ` |

The last row is where the Statement does real work. From an integral crossing with one term on cut 2 the adapter builds `B = cut₂ (vecMulVec u v)`, shows `Hyp B` and `1 − B = A * D`, and bounds the rank by the width of `A`.

**Replay.** I replayed that construction on explicit integral witnesses of `Crosses (Fin m) (Fin m) choose(m,2) 1` for `m = 1..5`. Each step holds and the bound is tight every time: `choose(m, 2) = rank(1 − B) = width(A)`. On 100 random integral quadruples the crossing identity holds exactly when `1 − B = A * D` does (check I2).

**Not vacuous.** `⌊exp q⌋₊ = 1` holds exactly for `0 ≤ q < log 2`, and `Crosses (Fin m) (Fin m) ⌊exp p⌋₊ 1` holds whenever `⌊exp p⌋₊ ≥ choose(m, 2)` (pad the witness with zero tables).

## 6. Is the Statement true and non-vacuous?

A formal statement that is false or empty would signal a wrong definition, so I checked each conjunct. All of this is finite computation and my own argument, not a kernel check.

**Conjunct 2.** The identity holds on all 16 Bool quadruples (check C1).

**Conjunct 3.** The witness `a = b = bit i − bit j`, `c = d = delta` satisfies the predicate over ℤ. Neither `(1, 0)` nor `(0, 1)` has a witness over GF(2), so `(1, 1)` is not a degenerate claim.

**Conjunct 4, swap bullets.** `Hyp (swap K 3)` and `rank(1 − swap K 3) = 3` hold over GF(2), GF(3), GF(4), GF(5), GF(7) and ℚ. More generally `rank(1 − swap K m) = choose(m, 2)` for `m = 1..5`.

**Conjunct 1.** Over a field, `rank(cut₂ B) ≤ 1` means `B (i,j) (i',j') = U i j' * V i' j`, so enumerating `(U, V)` enumerates every `B` with `Hyp`. I confirmed this exhaustively on GF(2) at `m = 2`: 226 matrices of rank at most 1, 226 outer products.

| Field | `m` | Enumeration | Cases | min `rank(1 − B)` | `choose(m, 2)` |
|---|---|---|---|---|---|
| GF(2) | 1 | all `(U, V)` | 4 | 0 | 0 |
| GF(2) | 2 | all `(U, V)` | 256 | 1 | 1 |
| GF(2) | 3 | all `(U, V)` | 262,144 | 3 | 3 |
| GF(2) | 4 | `U` diagonal 0/1, all `V` | 327,680 | 6 | 6 |
| GF(3) | 1 | all `(U, V)` | 9 | 0 | 0 |
| GF(3) | 2 | all `(U, V)` | 6,561 | 1 | 1 |
| GF(3) | 3 | `U` diagonal 0/1, all `V` | 78,732 | 3 | 3 |
| GF(4) | 2 | all `(U, V)` | 65,536 | 1 | 1 |
| GF(5) | 2 | `U` diagonal 0/1, all `V` | 1,875 | 1 | 1 |
| GF(7) | 2 | `U` diagonal 0/1, all `V` | 7,203 | 1 | 1 |
| ℚ | 2 | entries in {−1, 0, 1} | 6,561 | 1 | 1 |

"`U` diagonal 0/1" covers every `(U, V)` up to the change of coordinates `X = G Z H`, which preserves the rank; where both enumerations ran, they attain the same set of ranks (check F2). Random and structured samples never fell below the bound: GF(3) `m = 4` (600), GF(4) `m = 3` (1,500) and `m = 4` (300), GF(5) `m = 3` (1,500) and `m = 4` (300), GF(7) `m = 3` (1,000), ℚ `m = 3` (400), `m = 4` (120) and `m = 5` (20). The bound is sharp: over GF(2) at `m = 3` it is attained by exactly 168 pairs, the number of pairs `V = U⁻ᵀ` with `U` invertible.

**Conjunct 4, first bullet.** Over a field, `CrossesOver K ι κ p 1` holds exactly when some `(c, d)` has `rank(1 − B_cd) ≤ p`; I confirmed this by brute force on `Fin 2` over GF(2). The GF(2) run at `m = 3` covers all 2¹⁸ pairs `(c, d)` with minimum rank 3, so no `(2, 1)` crossing exists over GF(2). The same holds over GF(3) up to coordinates. Samples over GF(4), GF(5), GF(7) and ℚ found none.

**Conjunct 5.** An integral `(2, 1)` crossing on `Fin 3` would reduce mod 2 to one over GF(2). The exhaustive GF(2) run shows there is none, so conjunct 5 is true.

**Why conjunct 1 holds in general (sketch).** With `B` as above, `1 − B` is the map `X ↦ X − U Xᵀ V` on `m × m` arrays, and rank does not change under field extension, so take `K` algebraically closed. The substitution `X = G Z H` replaces `(U, V)` by `(G⁻¹ U Hᵀ, Gᵀ V H⁻¹)`, and `G`, `H` can be chosen to make the first lower triangular and the second upper triangular. That needs lines `ℓ`, `ℓ'` with `U ℓ' ⊆ ℓ` and `Vᵀ ℓ ⊆ ℓ'`, followed by induction on the quotients. For an eigenvector `a` of `U Vᵀ`, take `ℓ = ⟨a⟩` and `ℓ' = ⟨Vᵀ a⟩`; if `Vᵀ a = 0`, take `ℓ'` inside `ker U`, or `ℓ' = ⟨U⁻¹ a⟩` when `U` is invertible. In such coordinates a solution of `X = U Xᵀ V` that vanishes on and above the diagonal is zero, by induction on the row. So the kernel has dimension at most `m(m+1)/2`, and the rank is at least `choose(m, 2)`. The operator form, the invariance under the substitution and the triangular step are each confirmed on random instances (checks L1–L3); the existence of the two lines is argued, not computed.

## 7. Observations that are not gaps

- **Two conjuncts are not consumed.** The adapter discards conjunct 2 (the Bool identity) and conjunct 4 (the every-field block), and uses conjunct 1 only at `K = ℚ`. CLAIM.md's consumer section asks for nothing more, so this is no mismatch. It does mean the alignment of items 2 and 4 rests on the direct comparison in §1 alone, which is exact.
- **The Statement is redundant in the same way CLAIM.md is.** Conjunct 3 follows from 2, the first bullet of 4 from 1, and 5 from 4 at ℚ.
- **`Crosses` is a cleanroom copy, not the upstream constant.** The text is identical up to ℤ → `R` and `Type*` → `Type`. The copy reaches ℤ's operations through `CommRing ℤ` where upstream uses them directly; these are the same operations. That the two predicates coincide is established by reading, not by a kernel check. Upstream's own uses in `Route.lean` are at `I J : Type`, so the universe restriction loses nothing there.
- **Upstream `half` sits under `variable [Finite I] [Finite J]`; the copy does not.** `Bool` and `Fin n` are finite, so nothing changes for the Consumer.
- **Sharpness of the "2" is stated as a rank fact.** Neither CLAIM.md nor the Statement asserts `Crosses (Fin 3) (Fin 3) 3 1`; both assert `rank(1 − swap K 3) = 3` instead. The positive crossing is true over ℤ (explicit witness, check G3).

## 8. Files

Packet, read-only (SHA-256):

- `CLAIM.md` `f21ec2b8d68c03651ac1329b35ee5782f426b3157ca12167ac66ce0c2efc5c82`
- `Frozen.lean` `bc9805b94096f43577a29d1832ad0f1852bab438eb6859da247c8864ce5c3866`
- `TYPES.txt` `9a83dcbf642993b80d830cbf0fac7ff82697622b763aa692cb4a977bacb09679`
- `refs/CrossingDefs.lean` `1d251a398162ef26a981e2a2d2923b0b5ae12b8f16271647cf22aa1147dd79a8`
- `refs/Route.lean` `ae33968decdcdf1a39b2ac879c909450c7a7164017cf864ea0cb27e8c17d27e6`

Output directory:

- `REPORT.md`: this file.
- `verify_spec.py`: the checks. Run as `SI_BLIND_WORKER=1 nice -n 19 python3 -I verify_spec.py <packet_dir>`; it exits 1 with `EXPLICIT FAILURE` on the first failed check.
- `verify_spec.log`: its output, 199 `[PASS]`, 0 `[FAIL]`.
- `verify_spec.stderr.log`: empty.
- `SHA256SUMS`: detached checksums of the four files above.
