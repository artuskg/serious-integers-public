# Hostile cross-family audit of W20-BIG5-TURN2 (claims N01–N17)

**Decision.** No claim is refuted. Seven claims are **VERIFIED** after independent re-derivation or recomputation (N01, N04, N09, N14, N15, N16, N17). The other ten are **QUALIFIED**: each stands as scoped, but at least one numerical input was accepted from the package's own D/E replays without regeneration here. The main correction is to framing, not mathematics. The "B07 exponent `2` → `1/2`" is an endpoint (`η = 0`) and logarithmic refinement of the `X^{1/2+η}` mass bound that the [Turn-1 audit already derived](astra63_w20_audit_w20_big5_turn1_and_theorems.md#L75-L82). It concerns the `L^1` log-weighted mass `J_ρ`. It is not an improvement of the `L^2` masses `Σ X^{2β-1} J_ρ^2` in [coach review 02, Theorem A](../coach_reviews/review_02_fable_20261212.md#L88-L100). **Gate C remains 0/6.** No universal Lean statement is touched.

Verdict semantics: **VERIFIED** means every load-bearing step was re-derived or recomputed by this audit (or by an earlier committed audit that is cited). **QUALIFIED** means the claim stands with its stated scope, but a load-bearing numerical certificate was accepted from the package replays, or the scope must be narrowed as stated. **REFUTED** means a counterexample or a fatal gap was found.

## 0. Custody and replay

| Item | Result |
|---|---|
| Certificate ZIP | 75,095,944 B, 848 members, SHA-256 `5612ad081aefe99163d335cc1725cfbb165bf89f8283c129539385eb3136714d` (matches) |
| Report | SHA-256 `994487ef869139bc4471ae647e3a610f2d5fce1f25139e6c389eb35219091054` (matches receipt) |
| Guide / receipt / response | `7d3f42c3…c8e`, `d263e697…613`, `81599b29…17a` |
| Manifest | 847/847 member hashes re-verified by the package `--profile verify` and again by the independent verifier |
| Original statements tar inside ZIP | SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` (matches) |
| Receipt fields | postseal `PASS`, cutoffs `T=16776352102`, `P=26219680470`, Gate C `0/6`, 41 Lean files byte-identical |
| Run length | 14,640 s = **4 h 4 min**, not 4 h 10 min |

Fresh unpacking was done into a new remote directory using a standard-library ZIP extractor, since no `unzip` binary was available. The package verify profile passed (847 files). **The package's fresh `--profile quick` run was not re-executed in this audit**, because the in-session command was not authorized. The 13 quick controls are covered by the archive's sealed post-seal receipt and, for the claims that matter, by the independent checks below. The remote worker lacks `python-flint`, `mpmath` and `gmpy2`. Accordingly, the [verifier](../checks/opus55_w20_big5_turn2_hostile_audit_check.py) uses only the Python standard library, plus optional `gp` for field discriminants.

**Independent verifier result:** 62 checks pass (60 in `--quick` mode, which skips the sieve), with 0 failures. All 18 adversarial mutations are rejected (16 in `--quick` mode). Full run: see §11.

## 1. Verdict table

| Claim | Packet status | Audit verdict | Basis of verdict |
|---|---|---|---|
| N01 explicit `M_T`, aggregate `<2.472000002e-61` | PROVED-FULL + NUMERIC | **VERIFIED** | Every step (A3)–(A14) re-derived; certificate recomputed to 80 digits (§2) |
| N02 genuine period family | PROVED-FULL + NUMERIC | **QUALIFIED** | Same contour machinery as N01; family values `5.162e-203`, `1.361e-132`, `1.476e-82`, `1.187e-43` not regenerated |
| N03 confluent/spline/cluster extraction | PROVED-FULL + EXACT | **QUALIFIED** | Cap `6.2539e-138` recomputed; mechanism re-derived in outline; constant `8/3` and simple-target `8.946e-144` not re-derived; hypothesis `D≤19` never activated |
| N04 half-power mass and limsup | PROVED-FULL | **VERIFIED** | Re-derived (§3); novelty narrowed to the endpoint/log form |
| N05 cluster upper, paired second moments | PROVED-FULL + NUMERIC | **QUALIFIED** | Paired identity verified including bad prime; caps `8.476844`, `20.953840`, `C=529,832` and exponent `39.2412…` not regenerated |
| N06 Laguerre blocks; classifier refuted | NUMERIC | **QUALIFIED** | Enclosures not replayed; the refutation logic is sound |
| N07 strip-kernel weighted `H^1` optimum | PROVED-FULL | **QUALIFIED** | Outer-function extremal mechanism and sech-kernel normalization re-derived; full `E_d` constant chain not re-derived |
| N08 two scoped continuous minima | PROVED-FULL + NUMERIC | **QUALIFIED** | Not replayed; scope (two fixed families) correctly stated |
| N09 300M ledger and 12B known-factor extension | EXACT | **VERIFIED** | `π(3·10^8)` and the omitted count recomputed by an independent segmented sieve (§5) |
| N10 strict `T/P` tail witnesses | PROVED-FULL + NUMERIC | **QUALIFIED** | Adjacent crossing confirmed in the primary and independent JSON; mask, Selberg and field lemmas verified; `E_d` not independently recomputed; a witness, not a global minimum |
| N11 critical 300M `g=1` attempts contain zero | NUMERIC | **QUALIFIED** | Negative result not replayed; no positive claim depends on it |
| N12 even `n=1024` jet and residue `<1e-211` | NUMERIC | **QUALIFIED** | Residue arithmetic `3.19e-212` recomputed; row radii and the `n=512` ledger match; jet not regenerated |
| N13 entire `Q` and `Q'(1/2)` interval | PROVED-FULL + NUMERIC | **QUALIFIED** | Induction identity verified exactly; outward rounding verified; component values from package replays |
| N14 refuted classifiers and targets | REFUTED | **VERIFIED** | The refutations are correct |
| N15 untouched anchors | UNTOUCHED | **VERIFIED** | Accurate non-claim; Gate C `0/6` |
| N16 fixed-rational-phase cancellation | PROVED-FULL | **VERIFIED** | Re-derived from the Brauer–Hecke zero-free region (§7) |
| N17 `Δ≤√2` ⇒ genuine det-one | PROVED-FULL + EXACT | **VERIFIED** | Re-derived; exact `SL(2,5)` enumeration reproduces every table entry (§8) |

**Tally:** VERIFIED 7 (N01, N04, N09, N14, N15, N16, N17) · QUALIFIED 10 (N02, N03, N05, N06, N07, N08, N10, N11, N12, N13) · REFUTED 0.

## 2. N01 — the horizontal certificate, re-derived

Setting. `L(s,a⊗ω) = U_{a,ω}/G_ω`, where `G_ω = L((c+d)⊗ω)` and `U = L((a_0+c+d)⊗ω)`, with `c = Sym³a_0` and `d = Sym⁵a_0`. The verifier checks both induction identities exactly on `SL(2,5)`: `c+d = Ind_{H_12} χ_4`, where `χ_4(−I) = −1`, and `a_0+c+d = Ind_{C_10} χ` for all four odd primitive `χ`. Both functions are therefore entire Hecke L-functions. With inertia multiplicities `(4,3,3)` and `(4,4,4)` on `(1,θ,θ̄)`, a cubic twist leaves `3` and `4` invariants. This gives conductors `p^7` and `p^8`. The bad quotient is `(1+p^{-s})^{-1}`, consistent with `N_a = p`.

Step-by-step check:

1. **(A3)** On `−3/2 ≤ σ ≤ 9/2`, `|H| ≤ 2^{2d} Q² |s+5|^{2d}`. Left edge: the gamma ratio for `Γ_R(s+1)` is `π^{-2} |(−1/4+it/2)(3/4+it/2)|`, and `ζ(5/2) < 2`. Right edge: the Euler product. Phragmén–Lindelöf applies with finite order. Correct.
2. **(A4)** The thresholds `n ≥ 13` (disc) and `n ≥ 23` (segment) are exact: `38.5 ≤ 3n` and `46 ≤ 2n`.
3. **(A5)** `|G(3/2+it)| ≥ ζ(3/2)^{-10}`, using `|1−αx|^{-1} ≥ 1−x`. Also `ζ(3/2)^{10} ≈ 14,803 < 2^{16}`.
4. **(A6)** Jensen on radius `7/4` within radius `3`: `K_n = min{k : 12^k ≥ 7^k 2^{32} M_n²}`. Exact integer recomputation gives `K_{16600} = K_{16500} = 1367`, and `K−1` fails.
5. **(A7)** Harnack is applied in the **zero-free radius `7/4`**, not in radius `3`. There `g` is holomorphic, `|g| ≤ M_n²` and `log(M_n²/|g|) ≥ 0`. The ratio `h = (7+2√5)/(7−2√5)` corresponds to `r_* = √5/2 < 7/4`. This was the most likely failure point (zeros of `g` in the annulus), and it is handled correctly.
6. **(A8)–(A9)** `|b_α| ≥ |T−τ_α|/B`, uniformly in `σ`. The averaging lemma `∫_n^{n+1} log|t−τ| dt ≥ −1−log 2` (minimum at the centre) is checked in closed form. Summing over `m ≤ K` zeros gives some `T` with product `> (2e)^{−m} ≥ (2e)^{−K}`. Real coefficients of `F = G_ω G_{ω²}` give the same bound at `−T`.
7. **(A11)–(A14)** The kernel bound `C_0 = Γ(1/4)²/(2√π) = ϖ√2` is the maximum at `σ = 1/2` by log-convexity. The factor `(1+r²)/(1−|w|r)²` holds for `w = 1/2, 2` with `r = 0.499`. The factors `y^{−3/2}` hold for `y = 2/p, 1/(2p)`. The reflected side (height `2/5`) is dominated. The left horizontal half uses the genuine FE at the **same signed height**.

The 80-digit recomputation gives `M_T < 1.1816842463e-70`, `H_T = 3M_T/π < 1.1284253338e-70` and `C_p = 2.81477111483585e13`. All agree with the package JSON to better than `10^{-20}` relative. The sum `2.472e-61 + H_T + 1.447e-1759 = 2.472000001128e-61` is below `2.472000002e-61`. The `2.472e-61` term is the Turn-1 two-million-index Fourier certificate, which the Turn-1 audit independently bounded below `2.471168e-61`.

**Scope (unchanged and correct).** This is a bound on one signed aggregate of completed principal parts paired with kernel derivatives, for an existential rational `T ∈ (16600,16601)`. It is not a bound on any individual pole, residue or absolute mass. No zero list, GRH or Artin holomorphy is used. No gamma or conductor factor is omitted: `Γ_R(s+1)^{10}` and `Γ_R(s+1)^{12}` enter through (A3), and the conductor `p^7`, not the untwisted `p^6`, enters `M_n`. Mutation MUT-04 shows that `p^6` would change `K` to 1288 and fail the JSON match.

## 3. N04 — the half-power mass theorem, re-derived

Notation as in the packet: `X = 1+|t|`, `b = max(4, log X)` and `J_ρ = Σ_j b^{j−1} |ℓ_{ρ,−j}|` (raw coefficients).

1. **Kernel cost per pole.** For the `m = 2` kernel `h_δ = π^{−s} Γ((s+a)/2)² (s−1/2)^{2−a} e^{(1/2−s)(i(π/2−δ))}`, Cauchy on radius `1/B_X` gives `|Res| ≤ C X^{1+β} e^{−δ|t|} J_ρ`. This is [Turn-1 audit §2.3](astra63_w20_audit_w20_big5_turn1_and_theorems.md#L61-L69), which also yields the old exponent `2`. The kernel depends on `δ` only through its phase, so derivatives bring in **no** `log(1/δ)` factors. A worry about uncontrolled `(log 1/δ)^{j−1}` growth therefore does not apply.
2. **FE pairing.** Poles come in pairs `ρ = β+it` and `ρ' = 1−β+it`. The multiplier has size `≍ X^{1−2β}` on a disc of radius `2/b`, and its Taylor coefficients cost `(b/2)^k`. The Laurent convolution is therefore summable (`Σ 2^{−k} = 2`), and `J_ρ ≪ X^{1−2β} J_{ρ'}`. For `β ≥ 1/2`, the pair costs `≪ X^{2−β} J_{ρ'} ≤ X^{3/2} J_{ρ'}`. Without pairing, the exponent `1+β` reaches `2` (MUT-08).
3. **Endpoint lemma.** Suppose `I(x) = o(x^{−β_0} (log 1/x)^{m−1})`. Then `ε^m ∫_0^1 I x^{β_0+ε+iτ−1} dx → 0`, but a pole of order `m` gives the limit `c_{−m} ≠ 0`. This is correct. In Booker's cancellation branch, the surviving multiplier `−½ b_2 (2π)^{−s} Γ(s+1/2)(s−1)²` has no zero in the strip, and the Taylor remainders are `O(δ^{−1/2−ε})` with `ε < β_0`. Hence `S_δ ≠ o(δ^{−β_0−1/2} (log 1/δ)^{m−1})`. The non-cancellation branch gives the stronger obstruction `δ^{−3/2−u}`.
4. **Dominated convergence.** We have `δ^{β_0+1/2} (log 1/δ)^{1−m} X^{3/2} e^{−δX} ≤ C X^{1−β_0} (log X)^{1−m}`. Split at `X ≤ δ^{−2}`. Pointwise the bound tends to `0`, so finiteness of `Σ X^{1−β_0} (log X)^{1−m} J` contradicts step 3. Since `β_0 ≥ 1/2`, `Σ X^{1/2} J = ∞`.
5. **Limsup.** If `X^{3/2} (log X)^{1+ε} J ≤ C`, then with pole density `O(log T)`, `S_δ ≪ ∫ (log T)^{−ε} e^{−δT} dT = O(δ^{−1} (log 1/δ)^{−ε}) = o(δ^{−1})`. This is a contradiction. The verifier evaluates `δ ∫ (log T)^{−ε} e^{−δT}` and gets `0.344, 0.237, 0.166, 0.117` for `δ = 10^{−4}, …, 10^{−32}`. At `ε = 0` the value stays at `1.000` (MUT-09), so the `(log)^{1+ε}` is necessary for this argument.

**Exponent bookkeeping verdict.** There is no `L^1/L^2` or conductor slip. The `1/2` concerns the `L^1` functional `J_ρ`. Against the coach's `L^2` masses, Cauchy–Schwarz over the `≍ R log R` poles in `[R,2R]` loses a factor of `R^{1/2+o(1)}`. The new theorem therefore does **not** lower the `L^2` thresholds of [review 02](../coach_reviews/review_02_fable_20261212.md#L241). The same `S_δ`-direct argument proves the N05 cluster statements `Σ √n C_n = ∞` and `limsup n^{3/2} C_n > 0`. The second does not follow from the first by summation alone. The "every fixed order `m`" remark (threshold difference `1−β_0`) was checked as exponent arithmetic. Its gamma-coefficient identity was audited only for `m = 2`. It is not load-bearing.

No [active erratum](ACTIVE_ERRATA.md) conflicts with N04. The improvement over the Turn-1 audit's own §2.5 is the removal of `η`, the pole-dependent weight `X^{1−β_0} (log X)^{1−m}`, and the endpoint limsup with `(log)^{1+ε}`, replacing the Turn-1 `X^3 (log)^{2+ε}` counting form.

## 4. N02, N03, N05 — scope and hypotheses

- **N02.** The radial certificate (`T ∈ (5000,5001)`, joint count `1278`) has contour error `6.942e-352 < 7e-352` in the package JSON. It uses the same (A3)–(A10) chain that was verified in §2. The Chebyshev/Bessel family bounds were not regenerated (5,693,388 ball evaluations need Arb). The 51 finite Booker measurements are fixed parameters and do not reach `δ → 0`, as the packet says. Verdict: QUALIFIED.
- **N03.** The cap `(8/3) e^{1/2} ε [2(1+D/δ)]^{D−j} D^{j−1}`, with `ε = 5.162e-203`, `D = 19`, `δ = 1/100`, is maximal at `j = 1` and equals `6.253915e-138 < 6.254e-138`. The bound is tight. Taking `δ = 1/101` or `D = 20` breaks it (MUT-06, MUT-07). Mechanism: after conjugating by `e^{λ_0 t}`, each annihilating factor `(1 − ∂/μ)` with `|μ| ≥ δ` costs at most `1 + D/δ` against the `D`-fold box-spline test function. This explains the shape of the bound. The absolute constant `8/3` was not re-derived. All three hypotheses (full-window total order `≤ D`, separation `≥ δ`, carrier norm `≤ ε`) are stated and never discharged: the only available count is 4,261,491. No hypothesis is slipped, and the collision control (two poles with arbitrarily large opposite residues) correctly blocks any individual bound from the cluster norm.
- **N05.** The paired identity `D_{2,a} D_{2,b} = ζ² P/ζ(2σ)² · ((1−p^{−σ})/(1+p^{−σ}))²` holds away from `p` (Rankin–Selberg for unitary det-one doublets, `Ad a ⊕ Ad b = 3_a ⊕ 3_b`). At `p` the local factor is exactly `1`, because `D = I = C_3` makes Frobenius act by `+1` on the adjoint inertia line and `a_{p^k} = 0`. Dropping the correction factor or using Frobenius `−1` breaks the identity (MUT-10, MUT-11). The gap `39.24127892434566 + 3/2 = 40.74127892434566` is correct arithmetic. The cluster exponent and the numerical caps were not regenerated.

## 5. N09–N10 — arithmetic suppliers and cutoffs

- **Prime ledger.** An independent segmented sieve (§11) gives `π(3·10^8) = 16,252,325`, matching the packet.
- **Omitted indices.** `Σ_{3·10^8 < p ≤ 1.2·10^{10}} ⌊1.2·10^{10}/p⌋` was recomputed through `π` at the breakpoints `⌊X/k⌋`. It equals **1,854,524,131**, matching the packet. Retained plus omitted is `9,845,475,869 + 1,854,524,131 = 11.7·10^9`.
- **Sharp 3-adic mask.** `T_3(x) = (1−x)/(1−x³)²` has zero coefficients exactly at valuations `≡ 2 (mod 3)`, and `M(n) = 1 − 1_{9|n} + 1_{27|n}` vanishes only at valuation `2`. So `M` is a valid majorant. Dropping `+1_{27|n}` fails at valuation `3`, where the coefficient is `2` (MUT-14). An exact 27-cell scan gives `sup = 16/27`, `inf = −43/27` and total `59/27`. The density is `25/27`.
- **Selberg.** `min Q = 1/G` and `Σ|λ_d| = H/G` are verified exactly for `R = 30`. The identity `Σ_d (d/φ(d)) Σ_{m ≤ R/d, (m,d)=1} μ²(m)/φ(m) = Σ_n σ(n)/φ(n)` holds in general.
- **Strict crossing.** For both cutoffs, `log E(N) < 0 < log E(N−1)` holds strictly, in the primary C JSON and in the independent D/E JSON. Primary radii are `4.47e-31` (`T`) and `4.80e-31` (`P`). The response quotes the D/E radii `4.27e-31` and `5.45e-31`, which also exist in the archive. This is a provenance nuance, not an error.
- **Global optimality.** The packet does not claim global optimality, correctly.
- **Field data.** `disc(F) = p²` and `disc(sextic) = 6151² p⁴`, with 6151 prime. Sturm sequences give 5 and 6 real roots. `nfdisc` returns `p²` and `p⁴`. The index `6151` therefore leaks no bad prime, and the even `(5,0)` signature propagates. MUT-16 changes a constant and is rejected.

Possible-term ceilings of 3,745,071,579 and 11,682,854,996 per sum (doubled across both sums) are internally consistent with the receipt. The critical main values are still unevaluated, so N10 gives sufficient cutoffs, not nonvanishing.

## 6. N12–N13 — even jet and central derivative

- **N12.** All row radii satisfy `R_n = ⌈√n⌉`. The `n = 512` value `281.7145882063334802674` extends the [Turn-1 ledger value](astra63_w20_audit_w20_big5_turn1_and_theorems.md#L222). At `ρ_1`, `f` has a simple zero with certified `|f'(ρ_1)| ≈ 2.765e-3`, so `g = H/f` has pole order at most `1` there. Then `|Res| ≤ √2 · 6.23e-215 / 2.765e-3 = 3.19e-212 < 10^{−211}`. Zero is included. A finite jet proves no all-`n` estimate.
- **N13.** `a + b + v = Ind_{SL(2,3)}^{2.A_5}(a|_{SL(2,3)})` holds exactly. So `Q = L(τ, K_5)` for a tetrahedral `τ` over the quintic field, and `Q` is entire by Langlands–Tunnell (solvable image, cuspidal). The individual-doublet holomorphy is not used. The certified endpoints are `[−269215947.0217, 269215783.6989]`, outward-rounded to `[−269215948, 269215784]` (MUT-17 rejects `269215783`). The middle uncertainty is `332598.963… < 332599`. If both doublets were entire, each self-dual factor with root number `−1` would vanish at `1/2`, giving `ord ≥ 3`. Correct, and undecided.

## 7. N16 — fixed-rational-phase cancellation, re-derived

For fixed `r = a/q`, `e(rn)` splits into finitely many residue classes. Each class splits into twists `ρ⊗χ` with Euler-factor modifications at primes dividing `q`. By Brauer, `L(ρ⊗χ) = Π L(ψ_i)^{n_i}` with `n_i ∈ ℤ`. In the common classical zero-free region of the finitely many Hecke `L(ψ_i)`, the only possible singularity is an exceptional real zero `β_1 < 1` of a denominator factor. It contributes `O(x^{β_1} log^k x) = O(x e^{−c√log x})`. There is no pole at `s = 1`, because an irreducible two-dimensional `ρ⊗χ` has no trivial constituent. Reciprocal factors are `≪ log|t|` in the region, and `|a_n| ≤ d(n)` controls the unsmoothing. Hence `Σ_{n≤x} a_n e(rn) = O_{ρ,r}(x e^{−c√log x})` with ineffective constants. Partial summation with weight `n^{3/2}` gives `δ^{−5/2} e^{−c√log(1/δ)}` against the lower `δ^{−1}`, so the power gap stays `3/2`. **Counterexample hunt:** if the phase denominator grows with `x`, the conductor of `ρ⊗χ` grows and the zero-free width shrinks, and the result fails as stated. The packet excludes this explicitly ("no growing-denominator uniformity"). VERIFIED.

## 8. N17 — the `Δ ≤ √2` theorem, re-derived and enumerated

Here `F(g,h) = t(g)t(h) − t(gh) − t(gh^{−1})`, and `Δ` is the **sup norm** of `F`. With `t = Σ m_χ χ` real-valued and `k = Σ m_χ²`, averaging `F(g,·)` against `t` gives `C = Σ m_χ (k − 2m_χ/d_χ) χ`. Both translated convolutions contribute `Σ m_χ² χ/d_χ`, using `t(h^{−1}) = t(h)`. Cauchy–Schwarz gives `‖C‖² ≤ Δ² k`. A negative coefficient `−n` gives `n²(k+2n/d)² > k²`, so `Δ > √k ≥ √2` for any nongenuine `t`. For genuine `ρ`, Cayley–Hamilton gives `F(g,h) = (det ρ(h) − 1) tr ρ(gh^{−1})`, hence `F(h,h) = 2(det ρ(h) − 1)`. A nontrivial finite determinant image contains a value at distance `≥ √3` from `1`, so `Δ ≥ 2√3`.

**Hidden-hypothesis hunt.** The determinant clause **needs the sup norm**. With the RMS-normalized defect, the standard `S_3` doublet (determinant = sign) has `Δ_rms = √2 ≤ √2` with nontrivial determinant (MUT-18). Its sup-norm defect is `4 ≥ 2√3`, consistent with the theorem. Any import must carry the sup-norm definition.

**Exact enumeration** on `SL(2,5)`, with `a`, `b` and `s = Sym³`, `v = Sym⁵` built from matrices over `F_5`:

- `Δ(a) = Δ(b) = 0`.
- `Δ(s−a) = Δ(s−b) = 6`, `Δ(v−s) = 5`, `Δ(v−a−b) = 8`.
- 76 subgroups, 49 of them cyclic.
- Proper-subgroup failures: five order-24 subgroups for `s−a`, `s−b` and `v−a−b`; none for `v−s`.
- On all 122 degree-two rows in `span(1,a,b,s,v)` with coefficients in `[−2,2]`, there is no violation of `Δ > √k` for nongenuine rows.

The table and the correction to the context are reproduced exactly.

## 9. Error and errata list

1. **Framing (N04):** "exponent `2` → `1/2`" should read: endpoint `η = 0` plus log/pole-order refinement of the Turn-1 audit's `Σ X^{1/2+η} J = ∞`, for the `L^1` mass `J_ρ` only. Do not transcribe it as an improvement of the `L^2` / Theorem A thresholds.
2. **Provenance (N10):** the response's displayed radii `4.27e-31` / `5.45e-31` are the D/E replay radii. The primary C witness has `4.47e-31` / `4.80e-31`. All are strict.
3. **N05 limsup:** `limsup n^{3/2} C_n > 0` follows from the direct `S_δ` kernel argument, not from `Σ √n C_n = ∞`. The statement is correct; cite the right proof.
4. **Fixed-order remark (N04):** the general-`m` multiplier `Γ(s+m−3/2)(s−1)²` is audited only at `m = 2`. Treat it as a remark.
5. **N17 import:** keep `Δ` as a sup norm (MUT-18).
6. **Run length:** 4 h 4 min (14,640 s).
7. **Not re-executed here:** the package quick profile, and all Arb-dependent family, jet and Laguerre regenerations.

## 10. Strategic import recommendations

| Attack | Import | Do not import |
|---|---|---|
| I (Pillar 1: ABC/GEOM/BMY) | Nothing; no Pillar-1 content | — |
| II (Pillar 2: PET-REP/Szpiro) | Nothing directly. The N10 Selberg identity `Σ|λ_d| = H/G` is a reusable exact lemma | — |
| III (Pillar 3: ARTIN/DED/ERH) | N01 explicit horizontal supplier (template with conductor-correct `M_n`); N04 endpoint theorem as the current lower jaw; N17 sup-norm threshold; N13 entire-`Q` identity; N16 as the fixed-phase upper jaw (gap `3/2`) | Any individual-pole exclusion; any `L^2` reading of N04; N12/N13 intervals as decisions |
| IV (41959 companion-value lane, where so designated) | N09/N10 cutoffs `16,776,352,102` / `26,219,680,470` as sufficient witnesses; sharp 3-adic mask | Calling either cutoff optimal; any nonvanishing before the improved-kernel main is evaluated |

Highest leverage next step for Attack III: an independent upper bound on the `L^1` mass reaching `Σ X^{1/2} J < ∞` on one half-strip for one genuine twist. That bound, combined with N04, would exclude poles.

## 11. Independent verifier

[opus55_w20_big5_turn2_hostile_audit_check.py](../checks/opus55_w20_big5_turn2_hostile_audit_check.py) (standard library; optional `gp`). It covers:

- archive custody (ZIP, report, receipt, manifest rehash, embedded tar);
- N01 recomputation and JSON agreement;
- N03 cap;
- N04 exponent lemmas and the limsup density test;
- N05 local identity;
- N09 sieve to `1.2·10^{10}`;
- N10 mask, Selberg, crossing and field discriminants;
- N12/N13 residue and rounding;
- N17 `SL(2,5)` and `S_3` enumeration.

The 18 mutations (MUT-01 … MUT-18) are all rejected. Full remote run: **62/62 checks pass, 18/18 mutations rejected**, exit 0, about 3 minutes wall time (the sieve to `1.2·10^{10}` dominates). Run-log SHA-256: `a1d9f97c25a29b68637fb263df3afeec027818854cf2ad7736e68d8b2f3e611e`.

## 12. Dual lists

**List B — independently proved, re-derived or certified here.** N01 selected-height horizontal certificate and finite polar aggregate (signed, existential `T`). N04 half-power `L^1` mass divergence, pole-dependent weight `X^{1−β_0} (log X)^{1−m}`, and endpoint limsup. N05 paired second-moment identity, including the bad prime. N09 `π(3·10^8)` and the 12B omitted count. N10 sharp-mask, Selberg, field-discriminant and strict-crossing facts. N12 residue arithmetic. N13 entire-`Q` induction identity and outward rounding. N16 fixed-phase cancellation. N17 coherence threshold and the full `SL(2,5)` table. N14/N15 refutation and scope statements.

**List A — open, unproved or remaining obstructions.** Even `41959` Artin holomorphy or automorphy. Any individual genuine pole exclusion. An independent `L^1` (or `L^2`) polar-mass upper bound reaching the N04 threshold. Genuine `A(X) = o(X)`. Finite unmatched excess for both embeddings. An even all-`n` Rankin–Jacobi bound. Exact vanishing of the degree-four residue. Critical `T/P` nonvanishing and the improved-kernel main values. Either decision on `Q'(1/2)`. Activation of `D ≤ 19`. Regeneration (outside the package) of the N02 family, N06 blocks, N07/N08 minima, N11 attempts and the N12 jet. All six universal anchors (ABC, AXD, ERH, ARTIN, DED, GEOM): **Gate C 0/6**.

Digest convention: for this report and the inbox card, the 64-hex digest slots of these two files are zeroed before hashing (UTF-8, LF). Literal digests are given at handback.

```yaml
completion_record:
  proved: "N01 horizontal certificate recomputed (M_T<1.1816842463e-70, aggregate<2.472000002e-61); N04 half-power L1 mass theorem and endpoint limsup re-derived; N09 pi(3e8)=16252325 and omitted 1854524131 recomputed; N16 and N17 re-derived; SL(2,5) Delta table 6/6/5/8, 76 subgroups/49 cyclic reproduced; N13 entire-Q induction identity exact"
  open_assumptions: "Package-only numerics for N02 family, N03 constant 8/3, N05 caps and cluster exponent, N06 blocks, N07/N08 constants, N10 E_d values, N11 attempts, N12 jet, N13 components; Booker branch analysis imported from the Turn-1 audit; package quick profile not re-executed here"
  refuted: "none in N01-N17; framing corrected: N04 is an L1 endpoint refinement, not an L2 improvement; N17 determinant clause fails under an RMS defect (sup norm required)"
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM: explicit horizontal supplier and endpoint mass jaw are reusable for Attack III; no anchor moves"
  audit_needed: "Arb-capable regeneration of N02 family, N12 jet and N10 E_d; independent derivation of the N03 constant 8/3 and the general-m Booker multiplier"
  next_attack: "Independent L1 polar-mass upper bound reaching sum X^(1/2) J < infinity on one half-strip for one genuine 41959 twist"
  deliverables_sha256:
    report: "attacks/wave-20/opus55_w20_big5_turn2_hostile_audit.md 0000000000000000000000000000000000000000000000000000000000000000"
    verifier: "attacks/checks/opus55_w20_big5_turn2_hostile_audit_check.py 8a5c28e78224158f9091cabeb4cad682b7753fdd8379f03195180cb864a4e7f6"
    inbox: "wiki/inbox/20261212-204200_opus55-agy_big5-turn2-audit_b5e2.md 0000000000000000000000000000000000000000000000000000000000000000"
```
