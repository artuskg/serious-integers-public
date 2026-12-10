# Stage-B Wave 10 Campaign W10-06 (`6 Pro`, Pure Mathematics + Exact Python): Wall 3 — Signed `5A`/`5B` Separation for the Totally Real `A₅` Field of Discriminant `41959²` Beyond the Polynomial Cartier–Manin Wall, and the First Local Object That Recovers `a_p(11a1)` With Its Sign at Ordinary Primes

## 0. Custody, Mode & Strict Pure-Mathematical Filter
- Attached archive: `statements_only.tar` (41 unmodified Lean `4.34.1` files; expected SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`). Verify the TAR SHA-256 first and read the exact definitions in `ArtinHolomorphy.lean` (lines 27–58) and `ExtendedRiemannHypothesis.lean` (lines 8–12).
- **DO NOT spend time writing uncompiled Lean code in this run!** Deliver **deep pure mathematics + exact Python/SymPy computational tests** (exact integer, finite-field, number-field and `p`-adic calculations). No `.lean` fence is required or expected.
- **No external network / tool bans:** NEVER run `lake`, `elan`, or `curl`; NEVER invoke external repo connectors; NEVER deliver `.zip` bundles.
- **Pure-Mathematical Filter Rule:** Only genuine mathematical constructions, rigorous proofs, exact counterexamples, and quantitative obstructions count. Never argue from human engineering timelines or library availability.
- **Do not repeat `W8-02r` / `W8-03r`.** §1.2 lists what those modules and their audits already established; every number in §1 was re-computed before this prompt was written. Start from there.

---

## 1. Pre-Flight Verified State

### 1.1 What the archive does and does not provide
- `ArtinHolomorphy.Statement` is `ArtinConjecture` (line 42): for every Galois extension `L/K` of number fields and every irreducible, nontrivial, finite-dimensional complex representation `ρ` of `L ≃ₐ[K] L`, an Euler factor `det(1 − z·ρ(σ) | V^I)` exists at every finite place (`IsEulerFactor`, line 34, with `inertiaInvariants`, line 27, and `IsFrobeniusAt`, line 31), and the product of the inverse Euler factors over the finite places is, for `Re s > 1`, the restriction of an entire function. **The statement contains no completed `L`-function, no gamma factor, no conductor and no functional equation.** Entireness is the number-field counterpart of the polynomiality used in §1.2.
- `ExtendedRiemannHypothesis.Statement` (lines 8–12) concerns Dedekind zeta functions only: an entire `Z` with `Z(s) = (s−1)·ζ_F(s)` for `Re s > 1`, all of whose zeros in `Re s > 0` lie on `Re s = 1/2`. The archive states no Riemann hypothesis for an Artin `L`-function or for `L(E, s)`; any such use must be routed through Dedekind zeta functions (for instance `ζ_L = ζ·L(χ₃)³·L(χ₃')³·L(χ₄)⁴·L(χ₅)⁵`). `L(E, s)` is not an Artin `L`-function (its Frobenius eigenvalues have absolute value `√p`, and its Galois representation has infinite image), so it does not occur in the Artin factorisation of any Dedekind zeta function, and `ExtendedRiemannHypothesis.Statement` gives no direct route to its zeros.

### 1.2 Already established in the campaign corpus (do not re-derive)
- **Function-field control.** Over `𝔽₁₁` put `F = x¹¹ − x`, `H = x²⁰+3x¹⁵+10x¹⁰+8x⁵+1`, `J = x³⁰+5x²⁵+5x²⁰+5x¹⁰+6x⁵+1`; then `J² = H³ + F⁵`, and `Y: y² = G = H³ + 2F⁵` with `v = y/J` is a genus-29 `A₅`-cover of the `v`-line. `#Y(𝔽_{11ⁿ}) = 24, 244, 2124` for `n = 1, 2, 3`. The Cartier–Manin matrix `M` has `det M = 2` and `det(I − TM) = (1+4T)³(1−4T)³(1+3T+2T²)⁴(1+4T²+2T³)⁵` over `𝔽₁₁`; the two three-dimensional isotypic spaces have Cartier eigenvalues `7` and `4`. Oriented factors: `L₃ = 1+√5·T+11T²`, `L₃' = 1−√5·T+11T²` (`L₃L₃' = 1+17T²+121T⁴`), `L₄ = 1+3T+2T²+33T³+121T⁴`, `L₅ = 1+4T²+24T³+44T⁴+1331T⁶`.
- **The polynomial wall.** With `φ = (1+√5)/2`, `Q_m = 1 − 11^m φ T^{2m} + 11^{2m} T^{4m}` and `Q_m'` its conjugate, replacing `(L₃, L₃')` by `(L₃·Q_m/Q_m', L₃'·Q_m'/Q_m)` preserves every subfield zeta function, the Weil circle, the functional equation, the series modulo `11^m`, and non-negative integral closed-place counts in all degrees; the first changed coefficient is `−11^m√5` in degree `2m`. The only defect is `4m` uncancelled simple poles: polynomiality of the Frobenius determinant on the exact isotypic crystalline space excludes the counterfeit, and no test at fixed `11`-adic precision does.
- **Direction of the non-abelian obstruction.** `A₅` is perfect, so the splitting field `L` satisfies `L ∩ ℚ(ζ_N) = ℚ`; congruence conditions cannot separate the two classes of order five. Open in the corpus: a multi-CM theta construction with a non-abelian Artin realisation.
- **`11a1`, height one.** At an ordinary prime the reduced invariant derivation satisfies `D̄^p = a_p·D̄`, and the uniform lower bound for the `p`-adic valuation of the jets `D^j f(0)` on integral series is `0`: a height-only functional is blind to the sign of `a_p`. Exact Honda equality fails (`c₅ − a₅c₁ = −20`, `c₉ − a₃c₃ + 3c₁ = 693`); the Atkin–Swinnerton-Dyer congruences hold (§1.4).

### 1.3 The totally real quintic (exact pre-flight data)
- `f = x⁵ − x⁴ − 18x³ − 15x² + 13x + 3`: `disc f = 41959²` with `41959` prime, five real roots, Galois group `A₅`; `L` is its splitting field. `f ≡ (x+4302)³(x+12190)(x+16862) (mod 41959)`, so the decomposition group at `41959` equals the inertia group and is the `C₃` fixing two roots (tame). Artin conductor exponents at `41959`: `2, 2, 2, 4` for `χ₃, χ₃', χ₄, χ₅`; `dim V^{C₃} = 1` for both `χ₃` and `χ₃'`, and both have the Euler factor `(1 − 41959^{−s})^{−1}` there.
- `L` is totally real and every irreducible character of `A₅` has Frobenius–Schur indicator `+1`. Hence `χ₃` and `χ₃'` have the **same** gamma factor `Γ_ℝ(s)³`, the same conductor `41959²`, and root number `+1`: `Λ(s, χ) = 41959^s·Γ_ℝ(s)³·L(s, χ)` satisfies `Λ(s, χ) = Λ(1−s, χ)` for both, and both are real on `Re s = 1/2`.
- Character identities (exact): `χ₃ − χ₃' = √5·(1_{5A} − 1_{5B})`; `χ₃⊗χ₃ = 1 + χ₃ + χ₅`; `χ₃⊗χ₃' = χ₄ + χ₅`; `Ind_{C₅} ψ = χ₃+χ₄+χ₅`; `Ind_{C₅} ψ² = χ₃'+χ₄+χ₅`; `Ind_{D₅} 1 = 1+χ₅`; `Ind_{D₅} sgn = χ₃+χ₃'`; `Ind_{A₄} 1 = 1+χ₄`; `Ind_{A₄} ω = χ₅`.
- **The signed object.** `D(s) = Σ_{p ≠ 41959} Σ_{k ≥ 1} (1_{5A} − 1_{5B})(Frob_p^k)·(log p)·p^{−ks}` satisfies `√5·D(s) = −(d/ds) log( L(s, χ₃)/L(s, χ₃') )` exactly (no ramified correction). Its residue at a point `ρ` is `(ord_ρ L(s, χ₃') − ord_ρ L(s, χ₃))/√5`: the two families of zeros enter with opposite signs.
- **Squaring.** `g ↦ g²` exchanges `5A` and `5B`, and `#{g ∈ A₅ : g² ∈ 5A} = #{g : g² ∈ 5B} = 12`. The prime-square part of `D` is therefore the prime part with the opposite sign at `√X`, and the Chebyshev-bias constant `−1 + #{g : g² ∈ C}/#C` is `0` for both classes: **no bias term of size `√X` exists.**
- **Brauer route.** Inertia has order `3`, so `L/L^{C₅}` is unramified at every place: `ψ` and `ψ²` are class-group characters (conductor `(1)`, trivial at the twelve real places) of the degree-12 field `L^{C₅}`, `5` divides its class number, and `L(s, χ₃)/L(s, χ₃') = L(s, ψ)/L(s, ψ²)`.
- **Quadratic base change of the control is blind:** over `𝔽₁₂₁` both `L₃` and `L₃'` become `1 + 17T + 121T²`.
- Orientation rule used for the census: for a prime `p` with `f` irreducible modulo `p` and `θ` a root in `𝔽_{p⁵}`, `∏_{0≤i<j≤4} (θ^{p^i} − θ^{p^j}) = ±41959` in `𝔽_p`; `+` is labelled `5A`, `−` is labelled `5B` (`p = 2` is `5B`, from a 2-adic lift).
  - `5A` through `400`: `7, 29, 41, 43, 59, 71, 151, 179, 241, 251, 257, 263, 269, 277, 313, 349, 373, 397`.
  - `5B` through `400`: `2, 5, 11, 47, 67, 109, 127, 167, 197, 223, 229, 281, 307, 359`.
  - Census in class order `(1, 2, 3, 5A, 5B)` and `B₅(X) = Σ_{p ≤ X, 5A} log p − Σ_{p ≤ X, 5B} log p`:

    | `X` | primes | census | `B₅(X)` | `B₅(X)/√X` |
    |---|---|---|---|---|
    | `5000` | `669` | `(11, 164, 216, 133, 145)` | `−86.8110948949207…` | `−1.2277` |
    | `10⁴` | `1229` | `(21, 316, 385, 257, 250)` | `+82.6338053170750…` | `+0.8263` |
    | `10⁵` | `9591` (`41959` omitted) | `(161, 2488, 3147, 1903, 1892)` | `+167.7954307330176…` | `+0.5306` |

    The sign changes between `5000` and `10⁴`.

### 1.4 `11a1` (exact pre-flight data)
- `[0,−1,1,−10,−20]`: `y² + y = x³ − x² − 10x − 20`; `c₄ = 496`, `c₆ = 20008`, `Δ = −11⁵`, `j = −122023936/161051`; `Σ a_n qⁿ = q·∏(1−qⁿ)²(1−q^{11n})²`.
- `a_p` for `p ≤ 97` (point counts and the product agree): `2:−2, 3:−1, 5:1, 7:−2, 11:1, 13:4, 17:−2, 19:0, 23:−1, 29:0, 31:7, 37:3, 41:−8, 43:−6, 47:8, 53:−6, 59:5, 61:12, 67:−7, 71:−3, 73:4, 79:−10, 83:−6, 89:15, 97:−7`. Supersingular primes: `2, 19, 29` up to `100`; `2, 19, 29, 199, 569, 809` up to `1000`; `99` of them up to `10⁶`. There are `21` ordinary good primes up to `100`.
- Formal group in `T = −x/y`, `w = −1/y`: `w = T³ − T²w + (1−10T)w² − 20w³`; `ω = +dx/(2y+1) = dT/(1 + T² − 2w + 20Tw + 60w²) = Σ c_n T^{n−1} dT` with integers `c₁, …, c₁₅ = 1, 0, −1, 2, −19, −6, 5, −108, 691, 200, 89, 6490, −26139, −6482, −8891`, `c₂₅ = 1720374151`, `c₄₉ = 20554567301256440491`. All congruences `c_{np} − a_p c_n + p·c_{n/p} ≡ 0 (mod p^{1+v_p(n)})` with `np ≤ 130` and `p ≤ 97` good hold.
- **Height one already decides most primes:** `c_p ≡ a_p (mod p)` for every good `p ≤ 97`, and the Hasse interval `|a| ≤ 2√p` contains exactly one integer in the class of `a_p` for every ordinary `p ≥ 13` in the table (automatic for `p ≥ 17`, where `4√p < p`). It contains two at `p = 3, 5, 7`: `{−1, 2}`, `{−4, 1}`, `{−2, 5}`.
- **Order `p²` decides the rest:** `c_{p²} − a_p c_p + p` equals `693 = 9·77`, `1720374175 = 25·68814967`, `20554567301256440508 = 49·419480965331764092` at `p = 3, 5, 7`; modulo `p²` the wrong candidate fails in each case.
- **Cost data:** `|c_49|`, `|c_97|`, `|c_121|` have `20`, `40`, `50` decimal digits; `(1/n)·log|c_n| = 0.9075, 0.9423, 0.9475` at `n = 49, 97, 121`. The branch values of `T` are the roots of `10380T⁶ + 860T⁵ + 3519T⁴ − 316T³ + 138T² + 20T + 79`, three conjugate pairs of moduli `0.371741`, `0.386970`, `0.606453`.
- Normalised sums `θ_E(X) = Σ_{p ≤ X, p ≠ 11} (a_p/√p)·log p`: `0.9616` (`X = 50`), `−0.3858` (`100`), `−0.6349` (`200`), `37.7121` (`10³`), `74.1489` (`10⁴`), `310.7428` (`10⁵`), `628.7752` (`10⁶`). **Here a bias term does exist:** `Σ_{p ≤ 1000, p ≠ 11} (a_p²/p − 2)·log p = −1029.6881`, so the prime-square part of `−L'/L` contributes `+1029.69` to `θ_E(10⁶)`. Raw benchmark: `−Σ_{p ≤ 10⁶, p ≠ 2, 11} a_p log p = −93415.7429698435661058009146…`.
- The estimate still missing in the campaign is `Σ_{p ≤ X} a_p log p ≥ −C_ε X^{1+ε}`. The height-one construction works with one chain of lifts of length `m` in the dyadic window `√x ≤ m ≤ 2√x`.

---

## 2. Concrete Mathematical Tasks

### Task A — the signed `5A`/`5B` separation (number field and function field)
1. **Blindness theorem.** Prove exactly which data are unchanged by the exchange `χ₃ ↔ χ₃'` (equivalently `√5 ↦ −√5`, or the outer automorphism of `A₅`): subfield zeta functions and permutation characters, gamma factors, conductors, root numbers, the completed functional equation, and the pair `{L(s, χ₃×χ₃), L(s, χ₃'×χ₃')}` together with `L(s, χ₃×χ₃')`. Conclude what a separating invariant must use, and show how the orientation rule of §1.3 supplies it.
2. **Brauer-induction signed determinant.** Starting from `L(s, χ₃)/L(s, χ₃') = L(s, ψ)/L(s, ψ²)`, state precisely which analytic facts about `D(s)` (continuation, functional equation, location of poles) follow from `ArtinHolomorphy.Statement` and `ExtendedRiemannHypothesis.Statement` and nothing else. In particular decide whether the Dedekind-zeta hypothesis for `L` alone places every pole of `D(s)` in `Re s > 0` on `Re s = 1/2`.
3. **The sign on `Re s = 1/2`.** Derive the explicit formula for `B₅(X)`, with every term of size `√X` identified, using the facts of §1.3 (no bias term; residues `ord_ρ L(s, χ₃') − ord_ρ L(s, χ₃)`). Determine what can be proved about the signed residue measure on the critical line: common zeros of `L(s, χ₃)` and `L(s, χ₃')`, central vanishing, and an absolute bound for the residues in a window `|Im s| ≤ T`. Compare with the census table and extend it exactly to at least `10⁶`.
4. **Beyond the polynomial wall.** For the genus-29 control, determine which invariant that is not a fixed-precision polynomial test separates the genuine pair from every counterfeit `Q_m` at once. Candidates: Artin–Schreier–Witt (crystalline) data on the isotypic part at unbounded Witt length; the Rankin–Selberg pole structure of `L₃ ⊗ L₃` against `L₃ ⊗ L₃'`; base change (quadratic constant-field extension is blind by §1.3; examine geometric quadratic covers). Then state the number-field analogue. The function field has no archimedean place: say exactly what replaces the gamma factor there, and what in the number field replaces polynomiality beyond the entireness of §1.1.
5. **Verdict.** State a theorem of the form "under hypotheses `H`, `B₅(X)` has sign … / size … for the stated `X`", with `H` listed explicitly, or prove that the listed invariants cannot give one.

### Task B — the first local object recovering `a_p(11a1)` with its sign
1. For each of the `21` ordinary good primes `p ≤ 100`, tabulate the least order `n` and precision `p^k` for which the congruences of §1.4 among `(c_m mod p^k)_{m ≤ n}` leave exactly one `a_p` in the Hasse interval. Prove the pattern suggested by §1.4: `(n, k) = (p, 1)` for `p ≥ 13`, `(p², 2)` for `p = 3, 5, 7`, and prove that no smaller order works.
2. Identify the object intrinsically and compare the candidates: Cartier operator / Hasse invariant, higher-order jet, unit root of Frobenius on the formal group, Frobenius matrix on crystalline cohomology modulo `p^k` (trace `a_p`), canonical lift and Serre–Tate parameter, the Hecke correspondence `T_p` on `X₀(11)`, and the product formula of §1.4. For each give the **exact** cost as a function of `p`: degree in `T` (or in `q`), height and denominators of the coefficients (prove the exponential growth rate of `c_n` from the branch values in §1.4), and the size of the auxiliary data.
3. Aggregate over ordinary `p ≤ X`: give the total degree, height and index cost of imposing these local conditions simultaneously and compare it with the window `√x ≤ m ≤ 2√x`. Either exhibit a construction that fits the window, or prove a quantitative obstruction (which exponent of `X` is forced, and why). Use `θ_E(X)` and its positive prime-square term to say which sign of `Σ a_p log p` the construction must control.
4. Supersingular primes (`a_p = 0` for `p ≥ 5`) need no sign. Say what the object degenerates to there and confirm it on `19` and `29`.

---

## 3. Deliverable Format
- Verify TAR SHA-256 first and confirm all 41 archive files remain unchanged.
- Present complete mathematical derivations, explicit Python-verified tables/certificates (reporting exact scripts/checks run), and clear `PROVED` / `COMPUTED` / `REFUTED` / `OPEN` verdicts for every sub-claim. No uncompiled Lean file needed.
