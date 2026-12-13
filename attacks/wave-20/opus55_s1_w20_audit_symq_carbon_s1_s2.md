# Wave 20 · Independent hostile audit of the symmetric-q intake and Carbon Ultra B Seats #1–#2

- **Seat:** Opus 5.5 Seat 1, Ultra A, independent hostile pure-mathematics audit (zero `.lake`, zero tracked edits, offline pure Python only).
- **Inputs (custody verified):** staged batch archive SHA-256 `39c6b24b49bcfba4aaab69df73f3253731aceb1fe7bd406bffa84c8e180a8f36`; all declared seals of the three audited reports and both shipped verifiers recompute exactly (Astra body seal `b4849e4f…daf7`, Astra verifier `12457b2a…1833`, Carbon Seat #2 report `36de6bfa…153d` and verifier `ab99787e…17f3`, Carbon Seat #1 report `7febab39…ac90`).
- **Independent verifier:** [`attacks/checks/opus55_s1_w20_audit_symq_carbon_s1_s2_check.py`](../checks/opus55_s1_w20_audit_symq_carbon_s1_s2_check.py), written independently (it reads only the literal dual rows and observation balls from the Astra checker as theorem inputs). Result: **7,349 positive checks, 13/13 negative controls rejected, 0.40 s**.
- **Gate C:** **`0/6`** (unchanged). **Itemized ledger: `21 V / 9 Q / 2 R`** (V verified, Q qualified, R refuted). Seven further items are outside the batch and are not adjudicated (§2.3).

## Verdict summary

| Target | Claim | Verdict |
|---|---|---|
| Astra 41959 | Eight harmonic duals force every noncentral height `> 0.331` (g = 5, 39 R11 balls, Poisson sum `< 33`) | **V** as an implication. Orbit logic re-derived; the full certificate replays exactly (51 edges, 6,518 panels, 6,584 leaves); an independent float grid confirms every regional sign |
| Astra 3c | Zero-free closed disk of radius `1/(20 log f)` about 1 and `|L(1,χ)| > 1/(24 log f)` for every nonreal χ mod f, imprimitive included | **V.** Re-derived line by line. No break from small f, digamma, imprimitive `χ²` or `χ³`. It strengthens, and does not contradict, the Guo extension constants `1/(48 log f)` (disk) and `1/(392 log f)` |
| Astra SC-04 | `2.481471506846973 < V_1 < 2.481471506846976` | **V.** Independent 60-digit recomputation gives `V_1 = 2.4814715068469748153262…` |
| Astra cube | `Δ_ρ(f) ≥ r²(1−W)/200` for `|ρ| ≤ 1/4`, any N | **V.** Every constant checked exactly. Brute force on 223 inputs gives a minimum ratio of 0.169 against the required 0.005 |
| Carbon S2 KC-SYMQ-1 | Three-obstruction no-go | **V** for the three mechanisms. **R** for the threshold `M ≥ 17`: the Boolean 2→8 constant fails for **every** M ≥ 3. **R** for the progression values 245.43 and 15,707.8, which are asymptotics; the exact values are 247.232 and 15,714.951. **Q** for the scope `universal` |
| Carbon S2 engines | Descartes ETP and the Cos2Pi cut "transfer" to 41959 and SC-04 | **V** for the classical statements. **Q** for the transfer: Consequence B is unproved and does not match the 2D strip geometry |
| Carbon S2 KC-OAI-1 | `d_* = 25` crossover; (H-Mod1)/(H-Mod2) jump from F379 to ATG | **V** for the arithmetic (`d³ > 27(d−1)²` iff `d ≥ 25`) and for all flattening ranks being equal to d. **Q**: the crossover is sharp only for the displayed bound, and "unsound" should read "insufficient". The (H-Mod) content is outside the batch |
| Carbon S1 Y_N | `Y_N = {(t,2t−N,3t−2N)} ⊂ Y(1)³` shows that degree-sum bounds cannot bound optimal heights | **V**, with scope **Q**: it refutes only degree-only height bounds and leaves Effective-ZP Thm 1.1 untouched. The tag uses values outside the schema, and no verifier was shipped |
| Carbon S1 exports | Vojta Thm 13.1, Effective-ZP §§2–4, Mumford–Tate Prop 3.1 tagged `[theorem | independent_audit | universal]` | **Q.** Not supportable in Bucket 1. Downgrade to `unchecked`, Bucket 2. Withdraw "audit_needed: none" and "do not re-audit" |

---

## 1. LOAD-BEARING PROVED

### 1.1 41959 harmonic-dual implication `[implication | independent_audit | class]`

**Statement as audited.** Let G be a locally finite multiset in `|Re z| ≤ 1/2`. Assume G is invariant under conjugation and negation, has nonnegative integer multiplicities and exactly five atoms at `z = 0`. Assume `Σ_G K < 33` and `Σ_G h_j ∈ [m_j − e_j, m_j + e_j]` for the 39 R11 balls (`0 ≤ j ≤ 38`). Then every noncentral atom has `y > .331`. Through `y = .345` such an atom satisfies `.25 < x < .35`. No off-centre real pair occurs, and no critical-line pair occurs through `.35`. Some quartet has `x > .20, y < .54` and some quartet has `x > .23, y < .60`.

**Re-derivation.** h_j and K are even and real on the real axis, so every orbit pays its orbit size times one value. Since `h_j(0) = 1` and `K(0) = 2/3`, the noncentral sum is strictly below `B = Σ c_j(m_j − 5) + Σ|c_j|e_j + u(33 − 10/3)` because `u > 0`. The case analysis then runs as follows. Q (cap 3.99427 < 4) excludes quartets with `y ≤ .318`. Suppose a pair sits on an axis. If some quartet has `y ≤ .492`, then P charges more than `2·(5/4) + 4 = 13/2 > 6.496763`. Every other atom is nonnegative there, because the off-axis atoms below `.31618` would be quartets, which Q excludes. If no such quartet exists, E charges the pair more than `2 > 1.958037`. A (3.924207), B (3.940155) and C (3.279559) cover `[0,.5] × [.318,.331]` and also exclude `x ≤ .25` and `x ≥ .35` up to `.345`. X1 and X2 have negative caps, so each forces an atom in its omitted region, and any atom there is a quartet. Every step uses **integer orbit sizes**. A fractional orbit of weight 3.99 would survive Q (negative control). Every inequality and sign checks out.

**Certificate replay (finite, exact).** I ran the shipped integer routine row by row, each row under 2.1 s. Per row (edges/panels/leaves/max depth): Q 6/824/825/1, P 8/829/830/1, E 6/818/836/3, A 7/814/815/1, B 7/810/810/0, C 7/812/815/2, X1 5/805/826/2, X2 5/806/827/3. Totals: **51/6,518/6,584**, 66 splits, depth 3, and all eight caps (rounded up to millionths) match the report table. I re-derived the analytic budget. The tail bound uses `K ≥ 1/(4+y²)` (partial fractions with `a ∈ [1,2]`), `|sinh(z/4)| ≤ cosh(1/8)`, `cosh(1/8)^8 < 2` and `e^{1/4} < 9/7`, and `y^{-8}(4+y²)` decreases, so checking at `y = 50` suffices. The degree-16 interpolation remainder is `2L(21/16)^{17}/17! + u/16^{17}`. The Lebesgue bound is `Σ_k 16^{16}C(16,k)/16! = 16^{16}2^{16}/16!`. Both bisection substitutions cover the nonnegative cone. The Lagrange basis identity holds. Harmonicity, the minimum principle on the stated polygons and the tail together cover every claimed region.

**Independent numeric support (not load-bearing).** A double-precision evaluation of all eight rows on 9,372 points covering `y ≤ 50` reproduces every regional sign. The smallest margins against the price are: Q `1.09e-4`; P `8.77e-3` (axes, 5/4) and `2.42e-4`; E `2.67e-4`; A `1.79e-4`; B `1.80e-4`; C `1.82e-4`. All nonnegative regions are `> 0`.

**Joint item 3.** Transfer test 1 (the four inherited R10 rows) replays exactly: 25 edges, 36 leaves, 11 splits, depth 6, residual caps `499999/500000` and `−1741/5000`. Given the R10 caps, the first positive height lies in `(.331, .52248)`.

### 1.2 Nonreal Dirichlet characters, every modulus `[theorem | independent_audit | class]`

**Statement.** For every nonreal χ mod f (Euler factors at `p | f` omitted, imprimitive allowed), with `ℓ = log f`: `L(s,χ) ≠ 0` for `|s − 1| ≤ 1/(20ℓ)`, and `|L(1,χ)| > 1/(24ℓ)`.

**Line-by-line check, with the edge cases the brief asked about.**
- **Classical inputs.** The input is the order-one Hadamard product of the completed primitive function together with `Re B(χ*) = −Σ_ρ Re 1/ρ`. This gives `P_ψ(t) = Σ_ρ Re 1/(t−ρ) = ½ log q + γ_R(t+a) + Re L'/L(t,ψ*) ≥ 0`.
- **Digamma.** For `1 < t ≤ 9/8`, `ψ_0(x/2) ∈ (ψ_0(1/2), ψ_0(3/2))`. This gives `−2 < γ_R(t+a) < 0`, and `γ_R(t) ≤ γ_R(3/2) = −1.115 < −1`. The closed forms of `ψ_0` at `1/2`, `3/4` and `3/2` are checked to `10⁻¹⁰`. The bound `−ζ'/ζ(t) ≤ 1/(t−1)` follows.
- **Omitted primes.** `Re z/(P−z)` is monotone in `Re z`, with range `[−1/(P+1), 1/(P−1)]`. The primes `p | f, p ∤ q` have product dividing `f/q`, which gives `Re L'/L(t,ψ) ≥ P_ψ(t) − ½ℓ` for every nonprincipal ψ, primitive or not.
- **Upper bound.** `Re L'/L(t,χ) < P_χ(t) + ℓ` needs `log q > 4/3`. This holds because a nonreal primitive conductor is at least 5. Conductors 3 and 4 carry only real characters. Negative control: conductor 3 would fail.
- **Imprimitive powers `χ²` and `χ³`.** For order `m ≥ 4`, `χ²` and `χ³` are nonprincipal; they may be real or imprimitive, and that is harmless. They are priced only through `P ≥ 0` and the omitted-prime bound. At `m = 4`, `χ³ = χ̄` merges into B. Order 3 uses `1 + 2 Re z ≥ 0` on `μ_3` and never touches the principal `χ³`. For all `m ≥ 3`, `A/B ≤ 5/8` and `(W−A)/(2B) ≤ 13/16` (checked for `3 ≤ m < 40`; the pattern is constant for `m ≥ 7`).
- **Small f.** The proof needs `b = 1 + 1/(5ℓ) ≤ 9/8`, i.e. `ℓ ≥ 8/5`. The smallest modulus with a nonreal character is `f = 5`, where `ℓ = 1.6094 > 8/5`, so the condition holds there. Control: `f = 4` would fail, but it has no nonreal character. The margins are tight but strictly positive: `b(5) = 1.12427` against `1.125`; `ζ(b) ≤ 1 + 5ℓ < (45/8)ℓ` gives `9.047 < 9.053` at `f = 5`, and the margin grows with f.
- **Disk.** `(u+R)P_χ(b) ≤ (1/4)(25/8 + 13/16) = 63/64 < 1`. A zero with `d ≤ R` contributes at least `1/(u+R)` by the identity `(u+w)(u+R) − (u²+2uw+d²) ≥ (u−R)(R−w) ≥ 0` (2,000 exact random tests). The closed disk is excluded.
- **Integrated cost.** The ratio `(2w+u)/(2(w+u)) · (1+1/H) log(1+H)` is at most `(1+R/u) log(1+u/R) = (5/4) log 5` for all zeros with `d > R`; the grid maximum is `1.99710` against `2.01180`. Then `log|L(b)/L(1)| ≤ (63/64) log 5 + 1/5 = 1.78429 < log 6 = 1.79176`. Finally `|L(b)| ≥ ζ(2b)/ζ(b) > (45/32)/((45/8)ℓ)`, using `ζ(9/4) > 1 + 5/24 + 1/5 > 45/32`, which gives `1/(24ℓ)`.
- **Numeric sanity.** All 2,706 nonreal characters with `5 ≤ f ≤ 100`, primitive and imprimitive, satisfy `24 ℓ |L(1,χ)| ≥ 25.59` (minimum at f = 7).

**Comparison with the Guo extension.** The ledger's `1/(48 log q)` disk and `1/(392 log q)` lower bound remain true and are superseded by the stronger constants here. There is no contradiction.

### 1.3 SC-04 signed window `[theorem | independent_audit | finite_test]`

I implemented the computation independently, without using the Astra code:
- discriminant of `x⁵ − x⁴ − 18x³ − 15x² + 13x + 3` by an exact Sylvester determinant: `41959²`, with 41959 prime;
- no root in `F_2` or `F_4` and complete splitting over `F_32`, so the quintic is irreducible mod 2;
- Frobenius traces from root counts by brute force over explicitly constructed fields `F_{p^k}`;
- tent integrals `∫ Λ(t) sinh(τ(t)/2) e^{−iω(t−5)} dt` in closed form with 60-digit decimal arithmetic.

Census: 147 prime powers, 111 contributing, 17 proper powers. **`V_1 = 2.4814715068469748153262…`**, which lies inside `(…973, …976)` and agrees with the Astra exact transcript `2.48147150684697481532…`. The prime-only control gives `2.6302311540283042`, matching the report's stated value.

### 1.4 Quarter cube theorem `[theorem | independent_audit | class]`

For every N, every mean-zero `f` with `|f| ≤ 1` and every `0 ≤ r ≤ 1/4`: `Δ_ρ(f) ≥ r²(1−W)/200`, and for `N ≥ 1` also `Δ_ρ(f) ≥ (r²/1600) min_{i,ε} E|f − εX_i|`. No constant depends on N.

Every step was re-derived:
- **Algebraic layer.** `B = 4e_2`, `‖M‖² = 36e_3 ≤ 3WB`, `B = ⟨fL−1, A⟩ − ⟨v, M⟩`, and only level three survives in `⟨L³, h⟩`.
- **Hypercontractive layer.** `‖h‖_4 ≤ 3r√δ`, using `3^k r^{2k−2} ≤ 9r²`. The bound `‖Lh‖² ≤ UWr²δ` follows from the triangle inequality across levels and then Cauchy–Schwarz.
- **Constants (exact).** `U = 1232/225`; the r² coefficient is `−121/4 + 11 + 6U ≤ 55/4`; the variance polynomial is `12049/1280 ≤ 19/2`; the tangent-error bracket is `1876953125/7142933952 < 27/100`; the final coefficient is `4821/905600 > 1/200`; for `r ≤ 1/6` the coefficient is `8983259/81504000 > 1/10`; the distance constant is `1 + 121/28 ≤ 8`.
- **Identity check.** The exact tangent-error identity agrees to `10⁻¹³` at 3,000 random points.
- **Brute force.** All balanced Boolean f with `N ≤ 3`, plus random balanced bounded f with `N ≤ 4`: the minimum of `Δ/(r²δ)` is 0.169, far above 0.005.

The Astra shipped cube check also passes: 1,130 tables, 12 signed coordinates, 4/4 controls.

### 1.5 Carbon Seat #2: mechanisms that stand `[counterexample | independent_audit | class]`

- **Primitive projector.** On `U_{p^k}` (`k ≥ 2`), `I − E_p` has off-diagonal entries `−1/p`. Then `min (I−E_p)1_{1} = −1/p`, and `(I−E_p)1_{1}(1) = 1 − 1/p > 0 = (I−E_p)1_{fiber}(1)`, although `1_{1} ≤ 1_{fiber}`. Checked for `p ∈ {3,5,7}`, `k ∈ {2,3}`.
- **Sylow socle.** Every nontrivial subgroup of `1 + pZ/p³Z ≅ C_{p²}` contains the order-p socle, so no direct splitting exists (`p = 3, 5, 7`).
- **Progression growth.** `E S⁸ = 105m⁴ − 420m³ + 588m² − 272m ≤ 105m⁴` for Rademacher sums. The central Irwin–Hall density is `f_8(4) = 151/315` exactly. The exact progression ratios on `C_1032` (no wraparound, since `4(m−1) < 1032`) are `1012664/4096 = 247.232` at `m = 8` and `16478320352/32⁴ = 15714.951` at `m = 32`. Both exceed 105, which is the intended conclusion (see §4 for the misreported values).
- **Kernel identities.** `min λ = λ(87/197) = 24963/39400 > 633/1000`; `G(p) + G(1−p) = 2b(p)`; `D(2p−1) = 1 + b(p)/2`; and `256 S_9(t) − 1 = 36t² + 126t⁴ + 84t⁶ + 9t⁸`, checked exactly at 35 rational points.
- **Classical statements.** Strict total positivity of `e^{a_j q_i}`, the exponential Descartes rule and Consequence A (sign flips of positive-real simple recurrences) are classical and correct. The Cos2Pi identity `Σ(1 − cos 2πm̃_r) = 2Σ sin²(πm̃_r)` holds, with value 6 on `(1/2, 1/2, 3/4, 1/4)`.
- **Crossover arithmetic.** For `2 ≤ d ≤ 5000`, `d³ > 27(d−1)²` holds exactly when `d ≥ 25`. The diagonal `Y_d` and the little Coppersmith–Winograd tensor `U_d` have all three flattening ranks equal to d (exact ranks for `d = 3, 5, 7`).
- **Shipped verifier.** Carbon's verifier passes (502 checks, 30/30).

### 1.6 Carbon Seat #1: `Y_N` counterexample `[counterexample | independent_audit | class]`

Every claim was re-derived:
- **Degree.** `Y_N` is a line of degree 1.
- **Not in a modular relation.** `Φ_1 = X − Y` does not vanish on any coordinate pair. For `M ≥ 2`, `Φ_M` is irreducible in `C[X,Y]` of degree `ψ(M) ≥ 3` in Y, so no line `Y = aX + b` with `a ≠ 0` lies in `{Φ_M = 0}`.
- **Explicit check at M = 2.** Using the explicit `Φ_2`, which vanishes at `(1728,1728)`, `(8000,8000)`, `(−3375,−3375)` and at the 2-isogeny `(1728, 287496)`, the `t⁴` coefficients on the three coordinate pairs are `−4`, `−9` and `−36` for every N tested.
- **Special closure.** No coordinate is constant, so `⟨Y_N⟩ = Y(1)³` and `δ(Y_N) = 2`.
- **The optimal point.** All three pairwise diagonals meet `Y_N` only at `t = N`, so `z_N = (N,N,N)`. For N outside the 13 rational CM j-invariants, the smallest special subvariety containing `z_N` is the triple diagonal, so `δ(z_N) = 1 < 2`. The only proper over-variety of `z_N` in `Y_N` is `Y_N` itself, so `z_N` is optimal. Its height is `h(z_N) = log|N| → ∞`.
- **Conclusion.** No bound on the heights of optimal points can depend on `deg Y` alone.
- **Small identities.** `D = ∂_x − x^{p−1}∂_Y` gives `D^p = ∂_Y` (Wilson, `p = 3, 5, 7`). The skew Chow substitution `(fwᵀ − wfᵀ)y = f` holds. So do the level-4 dyadic guard `v_2(g² − 1) = v_2(g − 1) + 1` and `4j − v_2(j!) = 3j + s_2(j)`.

---

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 Qualified claims (Q, 9 items)

1. **[Q-S2a] LSI label and normalization.** `α = (1 − 2/M)/log(M − 1)` is the Diaconis–Saloff-Coste constant of the **complete-graph** (uniform-jump) chain on M points, not of the cycle. In the same normalization, `α → 1/2` as `M → 2`, so the two-point space and the cube have `α = 1/2`, not 1. The qualitative collapse stands.
2. **[Q-S2b] Theorem 1.2 scope.** The mechanisms refute **M-independent** Boolean constants only. M-dependent hypercontractivity on `C_M` does exist, so "rules out all positive-Markov-semigroup shortcuts" and the tag `universal` overclaim. The KC penalty "`M^{k−1}`" is not derived. The `gcd(p, p−1) = 1` "ring incompatibility" is heuristic, not a theorem. Correct tag: `[counterexample | independent_audit | class]`.
3. **[Q-S2c] Theorem 1.3 transfer.** Consequence B (a "(2S+2)-node Markov–Chebyshev LP" for 41959) is unproved and mismatched to the geometry. The 41959 atoms live in a 2D strip, and the critical-line restrictions `h_j(iy) = (sin(y/4)/(y/4))⁸ cos(jy/2)` oscillate rather than forming an exponential T-system. The Cos2Pi functional restates integrality exactly in a nonconvex form; it is not an LP cut. Its leverage is already realized by the integer orbit sizes in §1.1. This belongs in Bucket 2.
   - *Promotion gate:* a certified dual that strictly improves one §1.1 cap using such a cut.
4. **[Q-S2d] KC-OAI-1.** The "sharp crossover `d_* = 25`" is sharp only for the displayed bound `P(U_d) ≤ log₂(d−1) + (3/2)log₂3` against `w(Y_d) = (3/2)log₂ d`. It is not an "iff" about the true spectrum. Rejecting `< 3`-site steps "as unsound" should read "as insufficient for separation".
5. **[Q-S2e] Evidence inflation in the Seat #2 verifier.** At least 12 of 30 mutations are literal or hard-coded predicates (M10, M11, M13, M14, M20, M21, M22, M26, M27, M28, M29, M30). Suites 4.4 and 4.6 and the `r = 0` TwoPointValid check are tautologies. Many of the "exact checks" are float tolerance tests. The headline count `502 / 30/30` overstates the independent evidence.
6. **[Q-S1a] Scope of the `Y_N` counterexample.** It refutes only degree-only height bounds; heights must depend on the height of Y, and the coefficients of `Y_N` grow with N. It neither refutes nor weakens Effective-ZP Thm 1.1. The shipped tag `[counterexample | computational_audit | universal]` uses non-schema values. The text says "verified in pure Python", but `verifier: "none"`.
7. **[Q-S1b] The three "standalone unconditional exports".**
   - **Vojta Thm 13.1** is presented as a proof of Lang's 1986 geometric conjecture, a major open problem. The evidence offered consists of spot identities, and the step relies on `abc` Lemma 3.4 from a sibling manuscript in the same release.
   - **Mumford–Tate Prop 3.1** is described both as "zero internal gaps across all 1,725 lines" and as a "fast tripwire".
   - **Effective-ZP** lists Prop 6.1 and Lemma 15.6, which sit in sections that the same report says carry over 130 imports.

   None of this supports `independent_audit` in Bucket 1. Downgrade all three to `[theorem | unchecked | class]`, Bucket 2, and withdraw "audit_needed: none" and "do not re-audit … verified 100% standalone".
   - *Promotion gate:* a specialist line-level review of each proof against its cited inputs.
8. **[Q-S1c] Count.** The text says "0/10 target archive files", but 11 are enumerated: VojtaConjecture, four BombieriLang*, two ZilberPink*, ClassGroupsAndFields, two Skolem*, SerreUniformityQuestion.
9. **[Q-S1d] Schema.** Non-schema tag values appear (`obstruction`, `computational_audit`, `imported_unverified`, `conditional`). Bucket 3 holds an `[implication | independent_audit | conditional]` claim rather than a hunch.

### 2.2 Conditional premises of the verified items

- §1.1 is an implication. The 39 R11 balls, `Σ K < 33`, the five central atoms and (for item 3) the R10 caps are hypotheses. The input binding to the R11/R10 checker digests cannot be replayed from this batch.
   - *Promotion gate:* an independent re-derivation of the observational enclosures.
- §1.2 uses the classical Hadamard and gamma inputs. These are standard, but they are paper inputs, not computation.

### 2.3 Outside the batch, not adjudicated (7 items)

1. The R11 GOALS and R10 checker sources.
2. `window.md` and `window.py` (definitional fidelity of `V_1`; §1.3 reproduces the formula as implemented).
3. The Google and OpenAI repositories, locks, receipts and Arb replays.
4. Lean line claims in Seat #2 (Descartes, Cos2Pi product bound, CSReduction, Tensor) and the zero-`sorry` grep.
5. ATG (H-Mod1)/(H-Mod2), Thm 16.4, the planar-functional values, HeckeArtin semantics and the back-catalog F-family claims.
6. The internal proofs and line references of the six manuscripts.
7. The archive `.lean` targets quoted by Seat #1.

## 3. HUNCHES & UNEXPLORED BRIDGES

none

## 4. FAILED / REFUTED / NEGATIVE REGISTER

1. **REFUTED: the KC-SYMQ-1 threshold "cyclic factor order `M ≥ 17`"** `[counterexample | independent_audit | class]`.
   - *Setting:* the uniform-jump kernel `T_ρ = ρI + (1−ρ)E` on M points with the Boolean 2→8 constant `ρ = 1/√7`.
   - *Indicator test:* `f = 1_{0}` already violates `‖T_ρ f‖₈ ≤ ‖f‖₂` at **M = 9** and at every larger M checked. It holds at `M ≤ 8`.
   - *Perturbation test, every `M ≥ 3`:* take `f = 1 + εg` with g mean-zero. The second-order terms cancel exactly (`28ρ² = 4`), so `‖T_ρ f‖₈⁸ − ‖f‖₂⁸ = 56ρ³ε³ E g³ + O(ε⁴)`. Choosing `g ∝ (M−1, −1, …, −1)` gives `E g³ > 0`. This is checked to 50 digits for `3 ≤ M ≤ 16`, with a minimum excess of `1.9e-10` at `ε = 10⁻³`.
   - *M = 2:* `E g³ = 0` for every mean-zero g, so Bonami survives there.
   - *Replacement:* the obstruction applies for **every `M ≥ 3`**. The no-go is stronger than stated; only the safe-zone reading `M < 17` is wrong.
2. **REFUTED: the numeric values "245.43 at m = 8" and "15,707.8 at m = 32" on `U_1033`** `[counterexample | independent_audit | instance]`.
   - These are the asymptotics `(151/315)m³`. The exact ratios are `1012664/4096 = 247.232421875` and `15714.9508972…`.
   - The Seat #2 verifier never tests the stated numbers; its tolerance is 5%.
   - The conclusion (above 105) is unchanged.

**Proposed one-row ACTIVE_ERRATA update** (tracked edits excluded, so it is supplied here and in the card):

| Source Commit | Claim / Formula | Verdict | Verified Replacement / Required Guard | Audited In |
|---|---|---|---|---|
| `opus55_s1_symq_s1_s2` | Astra intake 41959 `> .331`, nonreal `1/(20 log f)` disk and `1/(24 log f)`, SC-04 window, quarter cube; Carbon KC-SYMQ-1 threshold `M ≥ 17` and progression values `245.43`/`15707.8`; Carbon S1 `Y_N` and the three standalone exports | **VERIFIED (4 Astra bounds, `Y_N`) / REFUTED (2 Carbon numerics) / QUALIFIED (exports, KC scopes)** | Boolean 2→8 at `ρ = 1/√7` fails for **every** `M ≥ 3` (indicator from `M = 9`; third-order `56ρ³ε³E g³`); exact ratios `247.232`, `15714.951`; Guo `1/48`, `1/392` superseded, not contradicted; Vojta 13.1, MT 3.1, EZP §§2–4 → `unchecked`, Bucket 2; `Y_N` refutes only degree-only height bounds. `21 V / 9 Q / 2 R`, `13/13` controls | `opus55_s1_w20_audit_symq_carbon_s1_s2` (`§§1, 2.1, 4`) |

## 5. DO-NOT-REDO & KILL CRITERIA

- **Do not redo:** re-proving the 3c disk or the quarter cube constants (exact here); re-certifying the eight 41959 rows on the same inputs (exact replay here); hunting a degree-only optimal-height bound (`Y_N`).
- **KC-SYMQ-1 (corrected):** IF a lane uses the Boolean hypercontractive constant `1/√(q−1)` on any cyclic factor with `M ≥ 3`, or after a primitive or signed projection, THEN halt.
- **KC-EXPORT-1:** IF a downstream lane cites Vojta Thm 13.1, Mumford–Tate Prop 3.1 or Effective-ZP §§2–4 as a premise THEN reject it until a specialist line-level review exists.
- **KC-41959-1:** IF a new 41959 claim drops integer orbit sizes, the omitted tail or any of the 39 balls THEN discard it. The next decisive step is the joint integer complement of a moving first quartet.
- **KC-NUM-1:** IF a verifier reports a quoted numeric value but tests it only against an asymptotic within a percentage tolerance THEN do not count it as an exact check.

```yaml
completion_record:
  proved: "[implication | independent_audit | class] Under integer orbits, five central atoms, Poisson sum < 33 and the 39 R11 balls, the eight 41959 duals force every noncentral height > .331 (exact replay 51 edges, 6,518 panels, 6,584 leaves; orbit logic re-derived). [theorem | independent_audit | class] Every nonreal Dirichlet character mod f has no zero in |s-1| <= 1/(20 log f) and |L(1)| > 1/(24 log f), imprimitive included; small f, digamma and imprimitive power edges checked. [theorem | independent_audit | finite_test] SC-04 V_1 = 2.48147150684697481532... in the stated window, independent 60-digit recomputation. [theorem | independent_audit | class] Quarter cube deficit r^2(1-W)/200 for |rho| <= 1/4, all N. [counterexample | independent_audit | class] Y_N in Y(1)^3 shows optimal heights are not bounded by degree alone; Carbon S2 projector, socle and progression mechanisms stand."
  open_assumptions: "41959 rests on R11/R10 observational inputs not replayable from this batch; 3c rests on the classical Hadamard and gamma inputs; SC-04 definitional fidelity to window.md is outside the batch; ATG H-Mod content, Lean line claims and the six manuscripts' internal proofs are not adjudicated."
  hunches: "none"
  refuted: "KC-SYMQ-1 threshold M >= 17 (the Boolean 2->8 constant 1/sqrt7 fails for every M >= 3; indicator from M = 9); Carbon progression values 245.43 and 15707.8 (exact 247.232 and 15714.951). Scope: these numerics only; no audited headline theorem refuted."
  do_not_redo: "IF Boolean HC constants are used on any cyclic factor M >= 3 or after a primitive projection THEN halt. IF Vojta 13.1, MT Prop 3.1 or EZP sections 2-4 are cited as premises THEN reject pending specialist review. IF a 41959 claim drops orbit integrality, tail or any ball THEN discard."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM - confirms four new Astra bounds as audited premises and corrects two Carbon numerics, one kill-criterion threshold and three overclaimed exports."
  audit_needed: "Specialist review of Vojta Thm 13.1, Mumford-Tate Prop 3.1 and Effective-ZP sections 2-4; independent re-derivation of the R11 observational balls."
  next_attack: "Certify a joint bound on the remaining integer orbits throughout each allowed first-quartet cell of 41959."
  deliverables_sha256:
    report: "attacks/wave-20/opus55_s1_w20_audit_symq_carbon_s1_s2.md 0d00175bc45fd39f5e205d41e1b3e55e443dbd9103a5db7b45a03b3af570dc66"
    verifier: "attacks/checks/opus55_s1_w20_audit_symq_carbon_s1_s2_check.py 64dd517d69bb8e4ece2a84427bda5e4f4d440c4584db075cfc5f0418cdc49d7a"
    inbox: "wiki/inbox/20261213-034500_opus55-s1-w20_audit-symq-carbon-s1-s2_01a5.md 7873f3720ed00554283d1bc548cbbf2d3a0ddc9acff285c5d586d9276a734f50"
```

**Seal convention:** replace the 64 hexadecimal characters on both the `report:` and `inbox:` lines by 64 zeros before hashing the UTF-8 LF bytes. The `verifier:` digest is the literal SHA-256 of the checker file.
