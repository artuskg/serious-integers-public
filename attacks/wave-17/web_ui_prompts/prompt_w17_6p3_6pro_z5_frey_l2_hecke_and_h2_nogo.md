# W17-6P3 — Wave 17 Phase-IV P0 Diophantine Engine: Coefficient-Prime `l = 2` Frey–Hecke Congruence Decomposition (Wave 1 `Axiom D`) & Characteristic-Blind `H2` No-Go Theorem

**Attached immutable archive:** `statements_only.tar` (`346,624` bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, 41 unmodified Lean 4 files).
**Execution note & smart fallback:** No Lean, Magma, or PARI/GP environment is needed or expected here. Implement exact modular-symbol / Brandt-matrix / Hecke-algebra computations directly in pure Python + SymPy (`Fraction` / exact integer linear algebra / Hermite & Smith normal forms) so every single congruence number, Eisenstein ideal index, and modular degree is 100% self-contained and exact!

---

## 0. Context, Ground Rules & Gate C (Strength Ledger)

Our immutable end goal is discovering and rigorously verifying the foundational arithmetic/geometric theory connecting all 41 unmodified Lean files in `statements_only.tar`.

**Relevant unmodified archive interfaces (verify line anchors directly against the attached TAR):**
- `AbcInequalityRationals.lean`, `SzpiroConjecture.lean`, `SzpiroConjectureSharp.lean`, `SharpMordellConjecture.lean`.

**Strict Rules:**
1. **Pure-Mathematical Filter Rule:** Only exact proofs, explicit counterexamples, and proved obstructions count.
2. **Gate C (Strength Ledger) & Anti-Renaming Law:** Every major theorem or obstruction MUST state its exact logical arrow (`<=`, `=>`, `<=>`, unconditional `ZFC =>`, or narrow class impossibility) against the five canonical anchors: `AbcInequalityRationals`, Wave 1 `Axiom D` (`m_f <<_eps N^{2+eps}` on Frey newforms), `ExtendedRiemannHypothesis`, `ArtinHolomorphy`, and `DedekindConjecture`. Do NOT propose another rank-1 carrier `(L_P, A_S, phi_P)` (already closed by Wave 1 `B20–B22` and Fable `1782802`: `phi_P = 1/rad(abc)` trivially passes every sheaf clause, so only the independent archimedean bound matters!).
3. **Mandatory Dual Lists:** End with **(A) Technical Uncertainties** and **(B) High-Impact Load-Bearing Claims** for independent cross-family verification.

---

## 1. Established Wave 1–17 `Z5` / `Axiom D` Inputs

For a primitive rational triple `a + b = c` normalized with `a = 3 (mod 4)` and `16 | b` (the Frey–Hellegouarch semistable domain), the Frey elliptic curve `E_{a,b}: y^2 = x(x - a)(x + b)` has squarefree conductor `N = rad(abc) / 2` (or `2 rad(abc)` depending on orientation; specifically for the dyadic family `A = 2^k, k >= 3`, `(A - 1) + 1 = A` or `A + B = C`, `N_k = 2 rad(A^2 - 1)` is squarefree!). Let `f` be the weight-2 newform of level `N` attached to `E_{a,b}` and `m_f` its **modular degree** (degree of optimal parametrization `X_0(N) -> E_opt`).

**Certified record findings:**
- **Wave 1 `B20–B22` (`Axiom D`):** The bound `m_f <= C_eps N^{2+eps}` on Frey newforms is equivalent to `AbcInequalityRationals` on triples with `16 | abc`. Specifically, on the dyadic family `A = 2^k` (`k >= 3`), `N_k = 2 rad(A^2 - 1)`, Wave 4 Brandt/Shimura reconstructions (`B117`) proved:
  $$\frac{(k - 2)\,\mathcal{U}_2}{128} \le m_f \le 8(k - 2)\,\mathcal{U}_2,$$
  where `U_2` is the Petersson / lattice norm of the primitive integral Brandt/Hecke eigenvector, leaving **`(k - 2) U_2 <<_eps N_k^{2+eps}`** as the exact remaining arithmetic estimate!
- **Semistable Frey Dyadic Pluriform Collapse (Carbon `90bb9c0` — Killing `Rival 3'`):** On EVERY semistable Frey minimal model `E_min: Y^2 + XY = X^3 + a_2 X^2 + a_4 X` (`16 | b`, `v_2(c_{4,min}) = 0`, `Sw_2 = 0`), the local `Z1` logarithmic pluriform threshold vanishes identically (`alpha_2(E_min, omega_min) = 0`, `M_2(m, q) = m lambda_2(q)` for `m >= 2`). Thus **base-place `p = 2` (`Z1`) is completely decoupled from `v_2(m_f)`** — the growth of `v_2(m_f)` (recorded as `m_f = 2` at `N = 30`, `m_f = 4` at `N = 42`, climbing to `2^{13}` on higher Frey levels!) is a **coefficient-prime `l = 2`** global phenomenon on the integral Hecke algebra `T_0(N) tensor Z_2`, driven by the reducible mod-2 Galois representation `E(Q)[2] ~= (Z/2)^2`!
- **Pure-Ring Frobenius Cheat on `H2` (Carbon `90bb9c0`):** Over `R = F_p[t]` as an unequipped ring `(R, +, .)`, even when `d/dt`, `t`, `deg`, and `P^1_lambda` are all forbidden, `R^p = {x^p : x in R}` is first-order definable and `R^p`-basis differentiation `D_u` reconstructs `d/dt` up to `F_p^x` and outputs `div(n_P)` for wild Mason–Stothers!

---

## 2. Part 1 — Coefficient-Prime `l = 2` Decomposition of Frey Congruence Numbers & Modular Degrees (`OBL-Z5-AXD`)

Directly attack **Carbon's `P0-2` & List A #3** using exact self-contained Python/SymPy Hecke-algebra and modular-symbol computations (working over `S_2(Gamma_0(N))` and `H_1(X_0(N), Z)` with exact integer linear algebra — NO approximate floating-point modular degrees!):

1. **Exact `l = 2` Hecke-Algebra & Congruence-Module Computation Across Growing Squarefree Frey Levels:**
   - Implement an exact modular-symbol / Manin-symbol (`P^1(Z/NZ)`) or Brandt-matrix calculator in Python/SymPy for **weight 2, squarefree level `N`** (specifically computing `H_1(X_0(N), Z)^+` and `H_1(X_0(N), Z)^-`, Hecke operators `T_p` and Atkin–Lehner involutions `W_q`, optimal newform eigenlines `f`, exact **congruence number `r_f`**, **modular degree `m_f`** — checking `m_f | r_f` and computing the exact ratio `r_f / m_f` via the Ribet–Zagier–Agashe formula! — and the **2-adic valuation `v_2(m_f)` and `v_2(r_f)`**!).
   - Execute this exact computation across an explicit suite of **at least 10 concrete Frey levels**, explicitly including:
     - Semistable Frey curves with **`N = 30`** (`(-5, 32, 27)`), **`N = 42`** (`(-1, 64, 63)`), **`N = 66`**, **`N = 102`**, **`N = 110`**, **`N = 114`**, **`N = 130`**, **`N = 138`**, **`N = 210`** (`2*3*5*7` — 4 primes!), and **`N = 510`** (`2*3*5*17` — the exact `k = 4` dyadic Frey level `A = 16, A^2 - 1 = 255 = 3*5*17`, checking against the recorded Wave 6 Hecke denominators `64, 32, 16` and endomorphism denominator `8`!),
     - PLUS at least **2 non-semistable small controls** (e.g., `N = 24` for `(1, 8, 9)` where `m_f = 1`, and `N = 32` for `y^2 = x^3 - x` where `m_f = 1`!).
   - *(Smart fallback if `N = 510` full Manin symbols exceed memory/time in the sandbox: use the exact `p = 2` / `q = 3` definite quaternion Brandt-matrix algebra of discriminant `2*3 = 6` at level `85 = 5*17`, or `2*5 = 10` at level `51 = 3*17`, which reduces matrix dimension by `6x–10x` while preserving exact `T_p` action and optimal lattice norms by Jacquet–Langlands + Ribet's level-raising theorem! Document exact dimensions and verify on `N = 30, 42, 66, 210` that both methods give identical `r_f` and `m_f`!)*
2. **Exact Structural Decomposition of `v_2(r_f)` and `v_2(m_f)` (Eisenstein/Tamagawa vs. Cuspidal-Cuspidal):**
   - For every computed Frey newform `f` of squarefree level `N`, compute the **exact decomposition** of the 2-adic congruence module `C_2(f) := (T_0(N) tensor Z_2) / (I_f + Ann(I_f))` (and `m_f` vs `r_f`):
     - **(i) Eisenstein ideal & Tamagawa component-group share:** Compute the exact 2-adic congruence between `f` and the **Eisenstein space** `E_2(Gamma_0(N))` (tracking `v_2(p - 1)` for `p | N`, the full `2^{\omega(N)-1}` Eisenstein subspace, and the Tamagawa product `prod_{p|N} c_p(E)`!). Note: how much of `v_2(m_f)` is explained unconditionally by `E(Q)[2] ~= (Z/2)^2` forcing `a_p(f) = p + 1 (mod 4)` (or `mod 2`) at all `p nmid N`?
     - **(ii) Oldform / Level-lowering share:** Compute the exact 2-adic congruence between `f` (new at `N`) and the **old subspace** `S_2^{old}(Gamma_0(N))` (especially oldforms coming from divisors `M | N` via Ribet's level-raising condition `a_q(g) = +-(q+1) (mod 2^r)`!).
     - **(iii) Purely newform-to-newform (cuspidal-cuspidal) 2-adic congruence share:** Compute the exact 2-adic congruence between `f` and `S_2^{new}(Gamma_0(N)) \ Q f`!
3. **Unconditional Structural Theorem & Carbon's `P0-2` Kill Verdict:**
   - Prove an **unconditional (`ZFC =>`) theorem** quantifying the exact lower/upper contribution of the Eisenstein + Tamagawa + oldform congruences to `v_2(r_f)` and `v_2(m_f)` on squarefree Frey curves with `E(Q)[2] ~= (Z/2)^2` (comparing explicitly against Pasten's `O(log rad)` / `omega(N)` budget!).
   - Directly adjudicate **Carbon's `P0-2` kill criterion:** As `omega(N)` and `k` grow (especially across `N = 30, 42, 66, 210, 510` and theoretically for general `N_k = 2 rad(2^{2k} - 1)`), does `> 50%` of `v_2(m_f)` come from:
     - (A) Eisenstein + Tamagawa + oldform (level-raised) visibility, OR
     - (B) irreducible-level cuspidal newform-to-newform congruences untouched by Eisenstein visibility?
   - Isolate the **EXACT irreducible arithmetic object** on `T_0(N)^{new} tensor Z_2` whose 2-adic index controls `(k - 2) U_2 <= C_eps N_k^{2+eps}` (`Axiom D`)!

---

## 3. Part 2 — Characteristic-Blind `H2` No-Go Theorem (`OBL-Z5-H2`)

Carbon (`90bb9c0`) proved that banning `d/dt` on `R = F_p[t]` alone fails because `R^p` is first-order ring-definable (`(x+y)^p = x^p + y^p`). Now settle **`OBL-Z5-H2`** rigorously:

1. **Formal Characteristic-Blind Signature `Sigma_CB`:**
   - Consider a global Dedekind/Euclidean domain `R in {F_p[t], Q[t], Z}` equipped ONLY with:
     - the ring operations `(+, -, *)`,
     - the family of normalized discrete valuations `{v_q}` over all nonzero prime ideals `q` of `R` (plus the archimedean/degree valuation `||.||_infty` satisfying the product formula), and
     - optionally, local residue-characteristic `delta_q`-jets at each prime `q` of finite residue field (like Buium's `delta_p(x) = (x - x^p)/p` on `Z`, or local Witt-vector lifts at each prime `q` of `F_p[t]`),
     - **STRICTLY BANNING** global `x -> x^p` / `R^p` / Cartier operators, global Kähler differentials `Omega^1_{R/k}`, and global subfields `k(lambda)`!
   - Test inputs are primitive coprime triples `(a, b, c)` with `a + b = c`, **`b != 1`**, and **hidden wild primes `pi(t) != t`** (e.g., `(pi(t)^p g, b, pi(t)^p g + b)` where `pi` is an arbitrary irreducible polynomial in `F_p[t]`, and matching integer triples `(p^p g, b, p^p g + b)` in `Z`!).
2. **Prove the Sharp `H2` No-Go / Separation Theorem:**
   - Prove rigorously (identifying the EXACT logical/model-theoretic or valuation-theoretic indistinguishability obstruction!) WHY **no uniform `Sigma_CB`-algorithm** (even with local `delta_q`-jets!) can simultaneously:
     (i) output the exact wild Swan-adjusted divisor `div(n_P)` on all separable wild triples in `F_p[t]` (detecting `sw_x >= [p | e_x]` at hidden wild primes `pi(t)`), AND
     (ii) produce a nontrivial height-bounding canonical element `n_P` over `Z`!
   - **Check the sharp boundary:** Identify the **SINGLE minimal extra primitive** beyond `Sigma_CB` that suffices to derive wild Mason–Stothers over `F_p[t]` (is it irreducibly the existence of a **finite base morphism `X -> P^1_lambda`** with an exact Hurwitz different formula, confirming Fable's `A3.1` kill criterion — or does a weaker local-to-global structure suffice?). Certify all wild `H2` test triples (with `b != 1` and `pi(t) != t`, `p in {3, 5, 7}`) in SymPy!

---

## 4. Required Output Structure & Verification Gate

1. **Executive Verdict Table** + **Gate C Strength Ledger Table** (explicitly marking what is `Unconditional (ZFC =>)` vs `<=> Axiom D <=> abc`).
2. **Archive Custody Receipt:** SHA-256 `fc095790...94a8`, 41 unchanged files, exact line anchors.
3. **Part 1 Full Proofs & Exact Python/SymPy Hecke-Algebra Table:** Complete table of `N, dim S_2, dim S_2^{new}, m_f, r_f, v_2(m_f), v_2(r_f)`, Eisenstein/Tamagawa share, oldform share, newform-to-newform share across all `>= 10` Frey levels (including `N = 30, 42, 66, 210, 510`!) + unconditional theorem + `P0-2` kill verdict.
4. **Part 2 Full Proof & Wild `H2` SymPy Certificates:** Characteristic-blind `Sigma_CB` No-Go proof, exact minimal separating primitive, and verified wild triples (`b != 1`, `pi(t) != t`, `p in {3, 5, 7}`) plus inseparable negative controls.
5. **Mandatory Dual Lists (List A & List B)**.
6. **Executed Verification Summary** including at least 4 mutation negative controls.
