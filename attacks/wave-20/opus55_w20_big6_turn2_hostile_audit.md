# Hostile cross-family audit of W20-BIG6-TURN2 (claims T01–T27)

**Decision.** No claim of the package is refuted. Twenty-one claims are **VERIFIED** by independent re-derivation or recomputation. Six are **QUALIFIED**: each holds as scoped, but a load-bearing step rests on an unrerun compiler receipt, a published theorem whose statement this audit did not check against the primary source, a degree-144 maximal-order computation recorded only as a receipt, or provenance metadata that cannot be checked from bytes alone. The Turn-1 E1/E2 retraction is correct. The pinned big-operator notation keeps the field discriminant outside every sum at all five cited source sites. **Gate C remains 0/6.** No universal Lean statement is proved, and no receiver is refuted.

Verdict semantics: **VERIFIED** means every load-bearing step was re-derived or recomputed here. Classical published theorems with standard statements, namely Bilu–Hanrot–Voutier (BHV) and Minkowski, are named inputs. **QUALIFIED** means the claim stands with its stated scope, but at least one load-bearing input was accepted rather than regenerated. **REFUTED** means a counterexample or a fatal gap was found.

## 0. Custody and replay

| Item | Result |
|---|---|
| External checksum file | 4/4 entries match. The file's own SHA-256 `3255a564…3500` matches the external review receipt |
| Research record | 1,117,737 B, `67e5220e…6763` |
| Package verifier | 344,833 B, `c3f14a26…c987` |
| Results JSON | 674,659 B, `de680fcc…f652` |
| Evidence archive | 1,451,035 B, `0d5664f4…0117`. It has 237 members, and all 236 manifest entries are re-hashed (size and SHA-256). The unpacked tree is byte-identical |
| Original statements tar | 346,624 B, `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All 41 Lean files are byte-identical to the archived copies and to the package provenance table |
| Response / review receipt | `f2854b42…c7b2` / `72bf229c…ad69` |
| Run length | 14,401 s (09:23:52–13:23:53 UTC), i.e. **4 h 0 min 1 s** |

**Package replay.** `W20_BIG6_TURN2_verify.py --selftest --archive … --kernel-receipt …` was run from a fresh scratch directory and passed **25/25 sections** in 24.2 s. It reported provenance `VERIFIED`, `universal_archive_anchors_closed = 0` and kernel-receipt status `VERIFIED-SEPARATE-KERNEL-REPLAY`. The package verifier hard-requires SymPy. The worker has none and has no `pip`. SymPy 1.14.0 and mpmath 1.3.0 (pure Python, the version the package states it was tested with) were therefore staged into an isolated scratch path for this replay only. Nothing system-wide was installed. Replay log SHA-256: `6f28a4a67f391bde423d9be336cc30f1ea701493475e3d9a5114caf59d60455f`.

**Independent verifier.** [opus55_w20_big6_turn2_hostile_audit_check.py](../checks/opus55_w20_big6_turn2_hostile_audit_check.py) uses the standard library plus optional `gp`; it does not use SymPy. On the remote worker it reports **72/72 checks pass and 28/28 adversarial mutations rejected**, exit 0, in 2.6 s, with `gp` used. Run-log SHA-256: `d4735da8ee5b1b88940c85b30a19bcb6e0aff5da0b222d95210df173a505bf8e`.

## 1. Verdict table

| Id | Claim | Audit verdict | Basis (verifier checks) |
|---|---|---|---|
| T01 | E1/E2 fully retracted: the discriminant sits outside the sum at SharpMordell:310, 373, 620, Height:222 and Shafarevich:47 | **VERIFIED** | Exact source text (L01). The pinned notation's sum body is `term:67`, above `+` at 65; precedence model in L02 and MUT-03; §2 |
| T02 | Eight positive Lean certificates, 65 printed dependency entries, no `sorryAx`; false parser control fails | **QUALIFIED** | Static audit of the sources plus a source-hash-bound receipt (L03–L09). By mandate, no fresh compile was run here |
| T03 | `H_N/δ_{F_N} = log(1+1/r)/(log P_N − 2 log I_N)`, with `H_N = h(λ/(λ−1))` and `D = P_N/I_N²` | **VERIFIED** | `disc f_N = P_N` symbolically; exact root intervals; height identity re-derived (B01–B02, §3) |
| T04 | `C(t) ∣ I_{N(t)}` and `I_{N(t)} > N(t)^{2/3}/4` for t ≥ 3 | **VERIFIED** | `f_n(t) = C²`, `f′_n(t) = C·B`, integrality of β, reciprocity, shifted positivity (B03–B05, B10) |
| T05 | `P_{N(t)} = C(t)² Q(t)`; Q irreducible; resultant and discriminant certificates | **VERIFIED** | Exact polynomial identity; Rabin test mod 59; `res(C,Q) = 63504`, `disc C = −448`, `disc Q = −2^52·3^12·7^10·68351` (B06–B08) |
| T06 | For t ≡ 3 (mod 7): `I = C(t)·s(Q(t))` and `D = sf(Q(t))` | **VERIFIED** | Local double-root argument re-derived (only p = 7 admits a triple root); 2 and 3 never divide P; `gp` exact check at t = 3, 10, 17, 24, 31 (B09, G01) |
| T07 | Hensel sequence: `I > N^{3/4}/(4√14)`, `D < 224 N^{5/2}`, `liminf H/δ ≥ 2/5` | **VERIFIED** | Exact integer inequalities for k = 1…12; `gp` gives v₂₃(I) = k for k = 1, 2, 3 (B12–B13, G02) |
| T08 | Saturated variants with lower limit 2/5 | **QUALIFIED** | Counting argument checked; the unit-index theorem (Louboutin, Choi–Kim) and the Beukers–Schlickewei fibre bound were not checked here |
| T09 | `δ_K = R(J) + w_K`, `0 ≤ w_K ≤ 8 log 2 + 5 log 3` for the glued fields | **QUALIFIED** | Arithmetic consistent: `w_K = (4/3)log 2 + (9/8)log 3` for both fields (E01–E03). The all-root-choice ramification theorem was not re-derived |
| T10 | `h_J` asymptotics and the certified values for J = 2^48, 2^120 | **VERIFIED** | An independent q-expansion reproduces all four certified intervals to 1e−24. The constant `−½log(π/6) − ⅙log 1728 = −½log(2π)` was re-derived (E04–E05) |
| T11 | `δ_K > 2h_J` in both fields; the 2^120 tame lower bound covers every everywhere-good field | **QUALIFIED** | Inequalities verified (E06). `δ_K` comes from the degree-144 field-discriminant receipts, which were factor-checked but not recomputed. The universal clause inherits T09 |
| T12 | `|D_{F_N}| ≤ 27 exp(24 H_N/√(3 j_N))` | **VERIFIED** | Hexagon norm, area 3, Minkowski scale, Hadamard (U01–U04, §4) |
| T13 | Char-p separation (Frobenius pair has index q²; separable pair index 1) | **VERIFIED** | Elementary (U05) |
| T14 | Small-section minimum `μ_N = I_N·c/((c+r)(c−b))` and `I_N^{1/3} < ρ_N < I_N^{1/3}·N/(N−3)` | **VERIFIED** | Trace argument and cyclicity re-derived (D06, D08, §4) |
| T15 | Explicit field N = 34035164023313702, I = 23^6, D_F = 49·20407·p; 37-node certificate; 529 < ρ < 529.00000000000005 | **VERIFIED** | Pratt check; local index at 7 and 23; integral basis; Gram determinant = D_F; ρ − 529 = 1.554e−14; `gp nfdisc` (D01–D10, G03) |
| T16 | `j_N = 1` for that field (Ennola 2004) | **QUALIFIED** | Substitution identity and hypothesis `3I < N−2` checked (D07). The theorem was confirmed only at abstract level, not from the primary text |
| T17 | Gaussian one-zero theorem (`n ↦ −n y_n/x_n` is injective) | **VERIFIED** | Proof re-derived (§5). Exact check on 216 bases with n ≤ 70 (R01–R03) |
| T18 | `h(b_n)/n → ½ log 5` with the stated two-sided bounds | **VERIFIED** | Re-derived; exact for n ≤ 400 (R04) |
| T19 | Affine exact two-zero realizability | **VERIFIED** | BHV reduction re-derived. 64,960 determinants recomputed independently, all nonzero; realization formula (R05–R07) |
| T20 | Restricted witness bound `B(6,H) = H` and the linear necessity example | **VERIFIED** | Literal `recStep`/`recSeq` model; H = 1936(N−6) gives first witness H/1936 + 5; 300 random cases (R08–R10) |
| T21 | Quadratic exact three-zero realizability | **VERIFIED** | 268 bases, 27,405 quadruples, 7,920 tie survivors recomputed, all determinants nonzero; example {1,2,3} (R11–R12) |
| T22 | Arithmetic-progression obstruction (no BHV) | **VERIFIED** | Re-derived; 400 randomized valuation instances (R14) |
| T23 | Bound `max(29, d+1)`, exact realizability for d ≥ 28, finite norm obstruction `B ∣ 44,890,625` | **VERIFIED** | Re-derived; counts 41 and 388; degree-28 realization with 29 zeros; 6+i case (R13, R15–R16) |
| T24 | Residual scope: degrees 3–27 at 388 bases, upper index (F18) open, slope one not refuted | **VERIFIED** | Accurate non-claims; base count 388 confirmed |
| T25 | Quarantine boundary for the late auxiliary D pass | **QUALIFIED** | Every frozen digest matches the archive (C09–C10). Non-exposure itself is metadata |
| T26 | Gate C 0/6; List A (universal receivers) empty | **VERIFIED** | No universal statement is touched |
| T27 | Custody and package replay | **VERIFIED** | §0 (C01–C08) |

**Tally:** VERIFIED 21 (T01, T03–T07, T10, T12–T15, T17–T24, T26, T27) · QUALIFIED 6 (T02, T08, T09, T11, T16, T25) · REFUTED 0.

## 2. E1/E2 retraction and the Lean certificates

**Source text.** The unmodified tar has these lines:

- `SharpMordellConjecture.lean:620`: `(∑ᶠ l ∈ P.bad, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) / finrank ℚ F`
- `:310` and `:373`: `a * ∑ l ∈ S, … + b * Real.log |(discr F : ℝ)| + B`
- `HeightConjecture.lean:222`: `((∑ w ∈ S, … + Real.log |(discr K : ℝ)|) / finrank ℚ K)`
- `ShafarevichVarieties.lean:47`: `1 + ∑ v ∈ S, … + Real.log |(discr K : ℝ)|`

**Precedence.** The pinned Mathlib notation files are hash-bound in the parser receipt (`Finset/Defs.lean` `e935efa9…`, `Finprod.lean` `0a222810…`). In those exact bytes, `syntax (name := bigsum) "∑ " bigOpBinders BigOpWith ? ", " term:67 : term` and `notation3"∑ᶠ " (...) ", " r:67:(scoped f => finsum f) => r` parse the body at precedence 67. That is above `+` (65), so the body stops before `+ log|disc|`. A Pratt-style precedence model applied to all five lines confirms this (L02). Lowering the body precedence to 64 reproduces the Turn-1 misreading (MUT-03). With empty bad support, `δ_F = log|D_F|/[F:ℚ]`, which is the package's corrected reading.

**Certificates.** The eight positive files are `W20_ParserCertificate`, `W20_NativeDiscriminantCertificate`, `W20_GaussianRecurrence/Positivity/Bound/CutoffCertificate`, `t2_c_native_gaussian` and `t2_c_zero_multiplicity`.

- They contain no `sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque` (comments stripped).
- They import only Mathlib, the original archive modules and each other.
- They contain 10+7+10+9+8+3+8+10 = **65** `#print axioms` lines.
- The receipt has exactly 65 namespace-qualified entries matching those lines. The axiom union is `{propext, Classical.choice, Quot.sound}`.
- The receipt binds the SHA-256 of every positive source (rc 0) and of the negative control, which is rc 1 with `unsolved goals ⊢ False`. That control encodes the Turn-1 empty-support inference.
- The pins are Lean 4.34.1 (`5045d005…`) and Mathlib `d13f23b7…`, and all 41 originals elaborated with rc 0.

The native-discriminant identities are `rfl`/`simp` consequences of the same parse. No definitions drifted: every native object is imported from the original modules, not redefined.

*Qualification (T02):* no compiler run was made in this audit. The verdict rests on static source inspection and a receipt whose bindings are internally consistent. The Lean scope is narrow: base `2+i`, and the `R = 0` parameter family for multiplicity. The affine, quadratic and higher-order theorems are paper proofs.

## 3. Cubic exceptional units and the order index

**T03.** `disc(f_N) = N²(N−1)² − 4(N−1)³ + 4N³ − 27 − 18N(N−1) = (N²−N−3)² − 32` holds identically. The root intervals follow from exact signs at `−1/N`, `−1/(N+1)`, `1`, `1+1/(N−2)`, `N−2` and `N−1`. Since λ and 1−λ are units, `bc = 1/r` and `(b−1)(c−1) = 1/(1+r)`. The conjugates of `α = λ/(λ−1)` are `r/(1+r) < 1`, `b/(b−1)` and `c/(c−1)`, and their product is 1. Hence `h(α) = −⅓ log(r/(1+r)) = H_N`. With `D = P/I²` this gives the identity, a pure rewriting.

**T04–T05.** All of `f_{1−N(T)}(T) = C²`, `f′ = C·B`, `N′ = 3(2T−1)C` and `X³f_n(1/X) = f_{1−n}(X)` are exact in ℤ[T]. The integrality of β (trace `B(t)`, `S₂ = 3t−n`, norm `C(t)`) was checked by exact integer charpoly computation at 78 values of t. Those quantities are polynomials in t of degree at most 36, so the identities hold identically. The α²-coefficient `1/C` gives `C ∣ I`. Since λ and λ⁻¹ are integral polynomials in each other, `I_n = I_{1−n}`. `4C(t) − t⁴` and `t⁶ − N(t)` have positive coefficients after `t = 3+m`, so `I > N^{2/3}/4`. `P(N(T)) = C²Q` holds with the printed monic degree-16 `Q`, `Q(1) = −23` and `Q′(1) = 2`. Rabin's test gives `T^{59^16} ≡ T` and `gcd(Q, T^{59^8} − T) = 1` over 𝔽₅₉, so Q is irreducible.

**T06, re-derived.**

1. `P` is odd and never divisible by 3.
2. A triple root mod p forces `3u = N`, `3u² = N−1` and `u³ = −1`, hence p ∈ {2, 7}. A brute-force search over p < 400 finds only p = 7.
3. At any other odd p ∣ P, the cubic splits over ℤ_p as quadratic × linear with unit resultant. A monogenic quadratic ℤ_p-order with discriminant valuation v has index `p^{⌊v/2⌋}`, so `v_p(I) = ⌊v_p(P)/2⌋`.
4. For t ≡ 3 (mod 7) we get N ≡ 3 and P ≡ 5 (mod 7).
5. `gcd(C,Q)` divides `res(C,Q) = 2⁴3⁴7²`, so C and Q are coprime on this progression. Therefore `I = C·s(Q(t))` and `D = sf(Q(t))`.

`gp nfdisc` confirms this exactly at t = 3, 10, 17, 24 and 31. A residue t ≡ 0 (mod 7) gives N ≡ 4 and `7 ∣ P` (MUT-11), so the progression restriction is necessary. *Specialization loophole:* t = 2922 lies on the progression with `v₂₃(Q) = 2`. Its index is ≥ 23·C(t), and `gp` gives `v₂₃(I) = 1`. This is exactly the package's own negative control against identifying the generic index C with the specialized one. It does not contradict (F9).

**T07.** `a_k` is the unique Hensel lift of 1 mod 23^{2k}. `b_k ≡ a_k (mod 23^{2k})` and `b_k ≡ 3 (mod 7)`, and `t_k = b_k + 7·23^{2k}`, so `t_1 = 6625`. For k = 1…12 the following hold as exact integer inequalities:

- `23^{2k} ∣ Q(t_k)` and `23 ∤ C(t_k)`;
- `7·23^{2k} ≤ t_k < 14·23^{2k}`;
- `(C(t_k)·23^k)⁴·4⁴·14² > N_k³`;
- `P_k² < 224²·N_k⁵·(C·23^k)⁴`.

The ratio lower bounds `log(N+1)/log(P/I_low²)` run from 0.3925 to 0.3993. Each exceeds `log(N+1)/(log 224 + 2.5 log N)`, which increases to 2/5 (0.39814 at k = 12). `gp` gives `v₂₃(I_{N_k}) = k` for k = 1, 2, 3, so no hidden extra 23-power appears at small k. No bad prime breaks the argument: 2 and 3 never divide P, 7 is excluded by the residue, and 23 is coprime to C(t_k) because C(1) = −1.

**Not proved (accurately disclosed):** the upper index bound (F18) `sf(Q(t)) ≫ t^{6+12η}`, saturation of the thin Hensel sequence, and any slope-one refutation.

## 4. Everywhere-good fields and the two-lattice obstruction

**T09–T11.**

- **Factorizations.** `2^42 − 27 = 37·16381·7256341` and `2^114 − 27 = 11·37·12589·148921·1984979·13712669301488701`, with every factor prime. Hence R(2^48) = 14.5560907918 and R(2^120) = 39.5093892919.
- **Field discriminants.** Each archived degree-144 field discriminant equals the product of its recorded prime powers (2^192·3^162·∏p^72). Then `w_K = (4/3) log 2 + (9/8) log 3 = 2.160135` for both fields, inside `[0, 11.038]`.
- **Heights.** An independent q-expansion uses `j(iy) = E₄³/Δ` and `h_J = −(1/12) log(|Δ(iy)| y⁶) − log 2π`. It reproduces all four certified height intervals, J = 8000, 54000, 2^48 and 2^120, to 1e−24. For example `h_{2^120} = 3.802043861294590`. The model `y² = x³ + Ax + B` with `ω = dz` has `Δ_W = Δ(Λ)`, which gives that normalization.
- **Asymptotics.** The asymptotic constant is `−½ log(2π)`. The gaps are −1.7e−13 at 2^48 and −4.2e−35 at 2^120.
- **Inequalities.** `δ_K > 2h_J` in both fields, and `R(2^120) > 2h_J`.

*Qualification:* the theorem `δ_K = R(J) + w_K` for every root choice, and the tame lower bound `δ ≥ R(J)` for every everywhere-good field, were not re-derived. The degree-144 discriminants are accepted PARI receipts.

**T12, re-derived.** On sum-zero log vectors, the height is `‖v‖₁/6`, a norm. `h(λ) = ⅓ log(1/r) < H_N` and `h(1−λ) = ⅓ log(1/(b−1)) < H_N`, both checked for N = 5…119 and at large N. With `h(α) = H_N`, the unit ball contains `H_N⁻¹·{|a|, |b|, |a+b| ≤ 1}`, a hexagon of area 3. In the λ, 1−λ coordinates the full unit lattice has covolume `1/j_N`. Minkowski then gives a nontorsion η with `h(η) ≤ 2H_N/√(3j_N)`. η generates the cubic field, and Hadamard gives `|D_F| ≤ |disc ℤ[η]| ≤ ∏(1+|η_i|²+|η_i|⁴) ≤ 27e^{12h(η)}`. A `gp` cross-check for N = 5…40 confirms `|D_F| ≤ 27 exp(24H/√3)`.

**T14, re-derived.**

1. Let `θ = 1/f′(λ)`. Euler gives `Tr θ = Tr λθ = 0` and `Tr λ²θ = 1`.
2. If `L(z) < 3/7`, then `|Tr z| ≤ L(1/(1+r) + 1/b + 1/c) < 7L/3 < 1` and `|Tr λz| ≤ L(r/(1+r) + 2) < 1`. Both traces vanish, so `z ∈ ℚθ`.
3. Then `m = Tr(λ²z) ∈ ℤ`.
4. Cyclicity of `O/ℤ[λ]` gives `mθ ∈ 𝔇⁻¹ ⇔ I ∣ m`. For the explicit field this is direct: the trace pairings of θ with the basis are `(0, 0, 1/I)`.
5. The weight `c/((c+r)(c−b))` is the strict maximum, so `μ = I·w`.
6. `κ³ = w³P/e^{3H}` exceeds 1 because w strictly exceeds the geometric mean of the three weights. It is below `N³/(N−3)³` because `P < N⁴`, `e^{3H} > N+1` and `w < 1/(N−3)`.

**T15.**

- **Factorization and primality.** `P_N = 7²·23¹²·20407·p`. The 37-node certificate (targets 7, 23, 20407, p) passes an independent per-factor Lucas check, and `gp isprime(p) = 1`.
- **Local index.** Mod 23, `f ≡ (X−13)²(X−20)` with N ≡ 0. `f(X−1) = X³ − ((u+7)/2)X² + ((3u+7)/2)X − u` with `u = 2N−1` is 7-Eisenstein (`v₇(u) = 1`). Hence `v₇(D) = 2`: 7 is tamely totally ramified, and *D_F is not prime*. The index is exactly 23⁶.
- **Integral basis.** With `s = 41057842`, `I ∣ f′(s)` and `I² ∣ f(s)`. β's characteristic polynomial matches the printed monic cubic. The trace Gram determinant of (1, λ, β) equals `D_F = 61231846960914331557905564143617534013116274075289`, and `gp nfdisc` agrees.
- **Side conditions.** `7I < 3(N−3)`, `1587·2·10^13 < N−3` and `D > (N+2)²` all hold.
- **Distortion.** Numerically, `ρ = 529 + 1.554·10^{−14}`. That is inside the claimed `(529, 529.00000000000005)` and inside the sharper `529·N/(N−3) = 529 + 4.66·10^{−14}`. `μ` lies in the package's rational interval.

**T16.** Substituting `X = 1−Y` into Ennola's `X³ + (l−1)X² − lX − 1` gives exactly `−f_N(Y)` with `l = N−2`, and `3I = 444107667 < l`. The statement "ε, ε−1 fundamental if `[O:ℤ[ε]] ≤ l/3`" was confirmed only at abstract level, so the verdict is QUALIFIED.

## 5. Pillar 2B recurrence theorems

**T17, re-derived.**

1. Reduce to a primitive base z = u + iv and let B be the odd part of `M = u² + v²`. Then B ≥ 5.
2. `x_n ≠ 0` because `z/z̄ ∈ ℚ(i)` is not a root of unity when `uv ≠ 0` and `|u| ≠ |v|`. The response leaves this step implicit.
3. An odd p ∣ B splits as `ππ̄`, with π ∣ z and π̄ ∤ z. Hence `gcd(y_k, B) = 1`.
4. Primitive coordinates satisfy `B^k ≤ X_k² + Y_k² ≤ 2B^k`.
5. The collision identity `2(n y_n x_m − m y_m x_n) = a y_{n+m} + (n+m)M^m y_a` follows from `Im(z^n z̄^m) = M^m y_a` and `Im(z^{n+m}) = y_{n+m}`. It gives `B^m ∣ a`, so a ≥ 5 and n ≤ 2a.
6. Coprimality gives `X_n ∣ nX_m` and `Y_n ∣ mY_m`, so `B^a ≤ 2n² ≤ 8a²`. This contradicts `5^a > 8a²` (a ≥ 5).

The proof is checked exactly on 216 primitive bases with n ≤ 70; nonprimitive bases give the same map.

**T18.** Let `g = gcd(n, x_n) ≤ n` and let m₀ be the larger height coordinate. Then `5^n = g²X² + y² ≤ m₀²g²(1 + 1/n²) ≤ m₀²(n²+1)`. The upper bound is trivial. Both are checked exactly for n ≤ 400. Dropping the `log n` term fails at 192 indices (MUT-28).

**T19.** Suppose there are three zeros with largest n > 30. BHV gives a primitive prime p ≥ n−1 with `p ∣ y_n` and `p ∤ x_n y_l y_m`, so `p ∣ c`, then `p ∣ Ql+R` and `p ∣ Qm+R`, hence `p ∣ Q, R`. That contradicts primitivity. The gap divisibility `B^a ∣ b ≤ 29` forces B ≤ 28. This audit independently enumerated the 16 primitive bases and their 64,960 determinants, and none vanish. The two-zero formula satisfies `Q* = −M^l y_{m−l}` and realizes `{l,m}` exactly in 60 random cases.

**T20.** For c ≠ 0, `X ∣ Qn+R` and `Y ∣ c` give `5^n ≤ (Qn+R)² + c²`, so `n < max(6, 2·bitlen T)`. `M⁶` is the constant coefficient, so it is ≤ H. Cramer's rule gives `T ≤ 18H² ≤ 54H²`. For c = 0, `N−1 ≤ |U(1)| ≤ H`. A literal model of `recStep`/`recSeq` reproduces `W(j) = U(j+1)` with the reversed list `[22, −231, 1460, −5775, 13750, −15625]`; the unreversed list fails (MUT-23). For Q = 1, R = −N, c = 0 (N = 15…89), `H = 1936(N−6)` and the first witness is `H/1936 + 5`. So no `o(H)` bound holds on the enlarged class.

**T21–T23.**

- **Valuation identity.** `v_π(r_n + i) = n·v_p(B)` holds, and divided differences give `Σ_j (r_{n_j} + i)/D_j = 0`, so the minimum must be attained twice.
- **Divisor bounds.** For four nodes, `B ∣ 5⁴·13²·17`. In any degree, `D_j ∣ 29!` gives `B ∣ 5⁶·13²·17 = 44,890,625`, from `v_p(29!) = (6, 2, 1)` at p = 5, 13, 17; at p = 29 the minimum is unique.
- **Quadratic census.** This audit independently recomputed the 268 bases, 27,405 quadruples and **7,920** tie survivors, and every determinant is nonzero.
- **AP obstruction.** `D_j = h^{d+1}(−1)^{d+1−j} j!(d+1−j)!` puts a unique minimum at the first node, without BHV.
- **Universal bound.** With BHV, thirty zeros for d ≤ 28 would be {1,…,30}, which contains a progression. Hence the bound is `max(29, d+1)`.
- **Realizations and counts.** A degree-28 weight realizes 29 prescribed zeros exactly, and a 3-set at 6+i (norm 37) is realized exactly. The counts 41 nontrivial norms and 388 exceptional bases are confirmed.

## 6. Provenance quarantine

The incident record dates the unsolicited exposure to 2026-12-12 11:40:45 UTC. Five frozen pre-exposure files match the archive byte for byte: `t2_d_residual_attack.md` `0fb6bffb…`, `t2_d_residual_primality.json` `750f8cd2…`, `t2_d_residual_results.json`, `t2_d_residual_verify.py` and `t2_d_pratt_generate.py`. Every boundary-receipt entry has expected = actual, and the incident-metadata digest matches. The 529 field and the codifferent theorems come from that frozen pre-exposure note. The final B family note states that it used only the accepted D note. The review receipt records that "no quarantined post-exposure mathematics entered the final archive". *Qualification:* non-exposure of the accepted content is a metadata assertion. The package correctly makes no zero-exposure claim.

## 7. Errata and corrections

1. **Run length.** The package records 14,401 s = **4 h 0 min 1 s**. The dispatch label "4 h 4 min" is not supported by any package artifact.
2. **Replay environment.** The default replay needs SymPy, and the worker has none. A scratch-only SymPy 1.14.0 was staged. The README's "no network, no Lean" claim holds, but it is not true that the replay runs on the standard library alone.
3. **529 field.** `D_F = 7²·20407·p` is not prime. The 37-node certificate proves the primality of 7, 23, 20407 and p. At 7 the field is tamely totally ramified, so halving the polynomial-discriminant valuation would be wrong there.
4. **Distortion size.** The actual excess is `ρ − 529 ≈ 1.55·10^{−14}`. The printed upper bound is conservative.
5. **Unstated step (T17).** `x_n ≠ 0` (no root of unity in `z/z̄`) should be stated explicitly.
6. **Scope of `B(6,H) = H`.** The bound applies only to the encoded affine Gaussian family. The literal unrestricted `SkolemBound` remains open, and the Lean certificates cover only base 2+i.
7. **Cramer constant.** `T ≤ 18H²` already suffices; `54H²` is slack.
8. **Not rerun here.** The fresh Lean compile, the degree-144 nfdisc, the ramification theorem for `δ_K`, and the published unit-index theorems.

None of these errata invalidates a claim. No row is added to the active-errata register, because nothing in the package is refuted (the E1/E2 retraction is the package's own).

## 8. Import recommendations (Waves 20/21)

| Attack | Import | Do not import |
|---|---|---|
| Pillar 1 (ABC native height, cubic carriers) | T03 exact identity with `I_N`; T14 `ρ_N ≥ min{3/(7Q_N), I_N^{1/3}}`; T15 529 countermodel to any `j=1 ⇒ μ ≤ C·e^{H−δ}` with C ≤ 529; D20 forbidden middle range; T07 explicit `I ≫ N^{3/4}` and liminf ≥ 2/5 | Any slope-one refutation; unbounded distortion without (F18); saturation of the thin Hensel sequence |
| Pillar 2 (recurrences, Skolem) | T20 restricted `B(6,H)=H` and its linear-necessity floor; T22 AP obstruction (no BHV); T21/T23 barycentric valuation lemma and the finite norm obstruction; T17 one-zero theorem; native `recSeqList` orientation (reversed coefficients) | Any unrestricted `SkolemBound`; extrapolation to degrees 3–27 at the 388 exceptional bases |
| Lean forensics | Parser certificate as a standing guard (`term:67` body); native discriminant identities | Re-raising E1/E2 |
| Elliptic gluing | `h_J = −(1/12)log(|Δ|y⁶) − log 2π`; tame cost `R(J)`; the conditional inequality `log J ≤ (6+ε)R(J) + 6 log log J + B_ε(C)` as a precise target | `δ_K = R + w_K` as unconditional without auditing the ramification proof |

Highest-leverage next step: prove (F18) on one infinite subsequence of the t ≡ 3 (mod 7) progression, i.e. `sf(Q(t)) ≫ t^{6+12η}`. That bound, together with T07/T14, would yield an infinite unbounded-distortion family for saturated or unsaturated cubic carriers.

## 9. Independent verifier

[opus55_w20_big6_turn2_hostile_audit_check.py](../checks/opus55_w20_big6_turn2_hostile_audit_check.py) has the following sections:

- [custody and quarantine](../checks/opus55_w20_big6_turn2_hostile_audit_check.py#L270-L360);
- [Lean static audit](../checks/opus55_w20_big6_turn2_hostile_audit_check.py#L496-L596);
- [cubic family and Hensel](../checks/opus55_w20_big6_turn2_hostile_audit_check.py#L597-L700);
- [unit lattice](../checks/opus55_w20_big6_turn2_hostile_audit_check.py#L793-L888);
- [529 field](../checks/opus55_w20_big6_turn2_hostile_audit_check.py#L889-L1020);
- [elliptic heights](../checks/opus55_w20_big6_turn2_hostile_audit_check.py#L1021-L1127);
- [Gaussian, affine, quadratic](../checks/opus55_w20_big6_turn2_hostile_audit_check.py#L1128-L1439);
- [28 mutations](../checks/opus55_w20_big6_turn2_hostile_audit_check.py#L1440-L1524).

Remote result: **72/72 checks, 28/28 mutations rejected**, exit 0, `gp` used.

## 10. Dual lists

**List B — independently proved, re-derived or certified here.**

- E1/E2 retraction (parser precedence at five sites).
- Cubic identity `H/δ = log(1+1/r)/(log P − 2 log I)`.
- `C(t) ∣ I_{N(t)}` and `I > N^{2/3}/4`; `P(N(T)) = C²Q`, Q irreducible.
- Exact specialization on t ≡ 3 (mod 7); Hensel bounds `I > N^{3/4}/(4√14)`, `D < 224N^{5/2}`, liminf ≥ 2/5.
- `h_J` values and asymptotics.
- Minkowski–Hadamard unit inequality; char-p separation.
- Small-section codifferent theorem and the explicit 529 field (certificate, basis, Gram determinant, ρ bounds).
- Gaussian one-zero theorem and the sharp height.
- Affine two-zero, quadratic three-zero and higher-order realizability (BHV input); AP obstruction; finite norm obstruction.
- Restricted `B(6,H) = H` and its linear floor.
- Custody and the 25-section replay.

**List A — open, unproved or remaining obstructions.**

- The upper index estimate (F18) on any infinite subsequence.
- Unbounded codifferent distortion.
- Saturation of the explicit Hensel sequence.
- Slope one: neither refuted nor proved.
- `δ_K = R(J) + w_K` and the universal tame lower bound (paper proof not re-derived here).
- The global inequality relating log J and R(J).
- Exact zero counts in degrees 3–27 at 388 bases.
- Unrestricted fixed-p `ThreeSets` and unrestricted `SkolemBound`.
- Full Lean formalization of the affine, quadratic and higher-order theorems.
- All six universal anchors (ABC, AXD, ERH, ARTIN, DED, GEOM): **Gate C 0/6**.

### HUNCHES & UNEXPLORED BRIDGES

Not load-bearing. The t ≡ 3 (mod 7) progression with prescribed 23-adic depth looks like a natural test bed for a square-divisor tail bound on `Q(t)`. The barycentric valuation lemma may transfer to other Lucas-type carriers.

### DO-NOT-REDO & KILL CRITERIA

Do not redo: E1/E2; substituting polynomial for field discriminant; equating unit saturation with order normalization; arbitrary initial data in place of carrier data; inferring global facts from finite prefixes. Kill criterion: if a proposed upper-index argument uses only prescribed local valuations on a CRT class, kill it, because the package's size-budget lemma shows it cannot reach exponent `3/2 − η`.

Digest convention: for this report and the inbox card, the 64-hex digest slots of these two files are zeroed before hashing (UTF-8, LF). Literal digests are given at handback.

```yaml
completion_record:
  proved: "E1/E2 retraction verified (sum body term:67 at 5 sites); cubic identity H/delta=log(1+1/r)/(log P-2log I); C(t)|I_N(t), I>N^(2/3)/4; P(N(T))=C^2 Q, Q irreducible (Rabin mod 59); exact specialization t=3 mod 7; Hensel I>N^(3/4)/(4sqrt14), D<224N^(5/2), liminf>=2/5; h_J recomputed to 1e-24; Minkowski-Hadamard unit bound; mu_N=I w and 529<rho<529.00000000000005 with full certificate; Gaussian one-zero, sharp height, affine/quadratic/higher-order realizability (64,960 and 7,920 determinants recomputed), AP obstruction, restricted B(6,H)=H"
  open_assumptions: "Lean certificates accepted from source-bound receipts (no fresh compile); degree-144 field discriminants and the delta_K=R(J)+w_K ramification theorem accepted; Ennola 2004, Louboutin/Choi-Kim unit-index and Beukers-Schlickewei inputs not checked against primary text; BHV used as a named classical input; non-exposure of accepted D content is metadata"
  refuted: "none in T01-T27; corrections: run length 4 h 0 min 1 s, D_F of the 529 field is 49*20407*p (not prime), B(6,H)=H is family-restricted, replay needs SymPy"
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM: exact two-lattice obstruction, certified 529 countermodel and restricted Skolem witness bound are reusable; no anchor moves"
  audit_needed: "Fresh pinned Lean compile of the 8 certificates; independent proof audit of delta_K=R(J)+w_K over all root choices; primary-source check of Ennola 2004 and Louboutin 2017 statements"
  next_attack: "Prove sf(Q(t)) >> t^(6+12eta) on an infinite t=3 mod 7 subsequence (F18), giving infinite unbounded codifferent distortion"
  deliverables_sha256:
    report: "attacks/wave-20/opus55_w20_big6_turn2_hostile_audit.md 0000000000000000000000000000000000000000000000000000000000000000"
    verifier: "attacks/checks/opus55_w20_big6_turn2_hostile_audit_check.py 8dbc1030b219d13ce83d346478ecaeab104cbbf1ae6dc56a7fd9eed9ac7d02cd"
    inbox: "wiki/inbox/20261212-210400_opus55-agy_big6-turn2-audit_b6e2.md 0000000000000000000000000000000000000000000000000000000000000000"
```
