# Wave 6 Research Attack `W6-03` — Wall 3 (Front 3 Core): Non-Abelian `A₅` Second-Moment Gram Determinant & Stepanov Pole Detection on $h(T) = T^5 + 20T + 16$

## Context & Verified Starting Point
You have the attached `statements_only.tar` (`41` Lean 4 statement files, including `ArtinHolomorphy.lean`, `DedekindConjecture.lean`, and `ExtendedRiemannHypothesis.lean`). Through Waves 1–5 we have **already kernel-verified in Lean `4.34.1`**:
- **Full `R6` (`[lean-direct]`):** `ArtinHolomorphy.Statement → DedekindConjecture.Statement` (including arbitrary non-normal `Compositum`).
- **Genuine `A₅` Benchmark (`W5-07`, Carbon-verified & Lean-audited):** $h(T) = T^5 + 20T + 16$ has polynomial discriminant $32000^2$, degree-5 field discriminant $1000^2$, Galois group $A_5$, resolved $5A/5B$ Frobenius classes for all unramified primes $p \le 500$ via Vandermonde orientation $\prod_{i<j}(\alpha^{p^j} - \alpha^{p^i}) \equiv \pm 32000 \pmod p$, irreducible 3-dimensional representations $\chi_{3a}, \chi_{3b}$ of exact Artin conductor $N(\chi_{3a}) = N(\chi_{3b}) = 40{,}000$, and 5-class Euler identity $E_J = E_R E_{\chi_{3a}}$.
- **Front-3 Obstructions Established:**
  - Fixed nontrivial Dirichlet twists (`(H1)–(H5)`) admit pole twins (`W3` Fable / Astra);
  - A simple pole of order $m$ in $L(s, \chi_{3a})$ contributes exact integer residue **$+m$** in $-L'/L(s, \chi_{3a})$, **but** a finite prime-weighted Fejér sum $\sum_{p \le X} w(p) a(p) p^{-s}$ cannot certify a pole-free box without an **independent upper bound on the off-target remainder $C$** (`W5-07`).

Meanwhile, in the November Sernau precedent (`grh-lean` `star_inequality`), the analytic breakthrough combined **three concrete ingredients**:
1. Short CM-theta jet columns;
2. Near-full rank from a **second-moment / Gram matrix**;
3. An **independent multi-twist lower bound** for the SAME Gram determinant, feeding a one-sided Landau / prime-sum contradiction!

## Strict Gate-A v3 Specification & Sandbox Rules (Mandatory)
- **NO uncoupled abstract proxy structs:** Bind strictly to unmodified `ArtinHolomorphy` / `ExtendedRiemannHypothesis` / `DedekindConjecture` OR concrete Mathlib objects (`Polynomial ℤ`, `ZMod p`, actual $A_5$ character table / Frobenius polynomials of $h(T) = T^5 + 20T + 16$, actual `DirichletCharacter ℂ q`, explicit Gram matrices). Every helper theorem MUST include positive + negative witnesses.
- **Pure mathematical truth only:** Compute explicitly in Python (`sympy` + `mpmath`) and prove exact quantitative bounds OR exact obstructions!
- **Offline sandbox rules:** Python/SymPy/mpmath available; NO `lean`/`lake` binary, NO network access, NO external downloads, NO `.zip`. Always include ONE complete inline fenced ```` ```lean ```` file verbatim in your response.

## Concrete Research Targets (Attack ALL THREE Parts Deeply)

### Part I — Explicit Hecke-Convolution & Rankin–Selberg Pole-Twin Discrimination on $h(T) = T^5 + 20T + 16$
1. Construct the **actual Dirichlet series & Euler product** of $L(s, \chi_{3a})$ for $h(T) = T^5 + 20T + 16$ ($N = 40{,}000$) for ALL primes $p \le 5000$ in Python (`sympy` + `mpmath`), resolving $5A$ vs $5B$ cleanly via Vandermonde orientation!
2. Compute explicitly the **Rankin–Selberg / Hecke-convolution Dirichlet series**:
   - $L(s, \chi_{3a} \times \chi_{3a}) = L(s, 1) \cdot L(s, \chi_3) \cdot L(s, \chi_5)$ (verify the exact $A_5$ tensor-product decomposition $\chi_{3a} \otimes \chi_{3a} = \mathbf{1} \oplus \chi_{3a} \oplus \chi_5$, and $\chi_{3a} \otimes \chi_{3b} = \chi_4 \oplus \chi_5$, and $\mathrm{Sym}^2 \chi_{3a} = \mathbf{1} \oplus \chi_5$, $\Lambda^2 \chi_{3a} = \chi_{3a}$!!),
   - Compare **head-to-head** against Fable's pole-twin counterfeit $L_{\mathrm{twin}}(s) = L(s, \chi_{3a}) \cdot \frac{\text{extra factor}}{\text{pole at } s_0 = \frac{1}{2} + i t_0}$ (which satisfies ALL fixed-twist functional equations `(H1)–(H5)`!):
     - **CRITICAL QUESTION:** Because $\chi_{3a} \otimes \chi_{3a}$ contains the **trivial representation $\mathbf{1}$** (giving a simple pole of $L(s, \chi_{3a} \times \chi_{3a})$ at $s = 1$ with known positive residue!), whereas an off-center pole of $L(s, \chi_{3a})$ at $s_0 = \sigma_0 + i t_0$ ($\sigma_0 \in [1/2, 1)$) creates a **double/higher pole** or **shifted pole in the Rankin–Selberg / second-moment convolution** $\sum_{n \le X} |a_{\chi_{3a}}(n)|^2 n^{-s}$:
       - Compute in Python (`mpmath`) the **exact non-negative Dirichlet polynomial / Selberg-Landau positivity functional** for $F(s) = L(s, \chi_{3a} \otimes \chi_{3a}) = \zeta(s) L(s, \chi_{3a}) L(s, \chi_5)$ vs a pole-bearing counterfeit!
       - **Exact quantitative test:** Can a **positive-coefficient tensor power** $(\mathbf{1} \oplus \chi_{3a} \oplus \chi_{3b} \oplus \chi_4 \oplus \chi_5)^{\otimes 2}$ or the **Brauer–Aramata–Frey–Booker virtual character positivity identity** (using the fact that $L(s, \mathrm{Ind}_H^{A_5} \psi)$ is KNOWN entire for all solvable subgroups $H \in \{A_4, D_5, D_3, C_5, C_3, C_2\}$!) produce a **one-sided Landau / Gram-determinant lower bound** that separates a genuine pole at $s_0$ from the off-target remainder $C$?!
       - Compute the exact **Brauer decomposition of $\chi_{3a}$** into induced 1-dimensional characters of cyclic/solvable subgroups of $A_5$:
         $$\chi_{3a} = \sum_i c_i \mathrm{Ind}_{H_i}^{A_5} \psi_i \quad (c_i \in \mathbb{Z})$$
         Verify the **MINIMUM possible negative-coefficient mass** $\sum_{c_i < 0} |c_i|$ over ALL Brauer expressions of $\chi_{3a}$ (using exact integer linear programming / rational linear algebra over $A_5$'s character ring!) — since EVERY negative coefficient $c_i < 0$ is the EXACT source of potential poles of $L(s, \chi_{3a})$!!

### Part II — Non-Abelian Multi-Twist Gram Determinant (Testing the Sernau `star_inequality` Analogue!)
1. Build the concrete **multi-twist Gram matrix** $G_{j,k} = \sum_{p \le X} w(p) \chi_j(p) \overline{\chi_k(p)} |a_{\chi_{3a}}(p)|^2$ (and its off-diagonal / shifted-argument version $G_{j,k}(t_0)$ across primitive Dirichlet twists $\chi_1, \dots, \chi_M$ coprime to $40{,}000$) for $h(T) = T^5 + 20T + 16$ in Python (`mpmath` + `numpy`) for $X \in \{500, 1000, 2000, 5000\}$ and $M \le 12$.
2. Compute its exact **eigenvalues, determinant, and rank ratio**, and test explicitly whether an **independent lower bound on $\det G$** (from orthogonality of primitive twists + known non-vanishing of Hecke/solvable $L$-values!) vs an **upper bound assuming a pole at $s_0 = 1/2 + i t_0$** yields a contradiction — OR prove the **exact quantitative shortfall** (how big $X$ and $M$ must be as a function of $N = 40{,}000$ and $|t_0|$, and whether the shortfall is polynomial or exponential in $|t_0|$)!

### Part III — Direct Comparison Against `ArtinHolomorphy.lean` & `ExtendedRiemannHypothesis.lean`
Inspect `ArtinHolomorphy.lean` and `ExtendedRiemannHypothesis.lean` in `statements_only.tar` in `/mnt/data`:
- Check the exact logical relationship between `ArtinHolomorphy.Statement`, `ExtendedRiemannHypothesis.Statement`, and Brauer's induction theorem (note: `ArtinHolomorphy.lean` states holomorphy for EVERY nontrivial irreducible complex representation of `L ≃ₐ[K] L` for ANY Galois extension of number fields $L/K$!).
- Determine whether `ArtinHolomorphy.lean` exposes any specific numerical/structural fingerprint (conductor, twist family, or Stepanov jet parameter) hinting at how the Dec 8 proof handles non-solvable groups like $A_5$!

## Required Output Format (Strict)
1. **Executive Verdict Table:** Part I (exact $A_5$ tensor decompositions, minimum Brauer negative-coefficient mass for $\chi_{3a}$, Rankin–Selberg / Landau positivity test on $h(T) = T^5+20T+16$), Part II (explicit multi-twist Gram matrix eigenvalues/determinants and exact quantitative gap vs Sernau's `star_inequality`), Part III (`ArtinHolomorphy` / `ERH` structural analysis).
2. **Exact Proofs & Python/SymPy/mpmath Verification Logs:** Full character-ring computations, Brauer-induction minimum-mass proof, Frobenius counts up to $p \le 5000$, and Gram-matrix numerical tables.
3. **Standalone Lean `4.34.1` Deliverable — MANDATORY COMPLETE INLINE FENCED ```` ```lean ```` BLOCK:**
   - Include **ONE complete, self-contained Lean `4.34.1` (`Mathlib v4.34.1`) file** named `Wave6_Wall3_A5_BrauerMass_And_RankinSelberg.lean` verbatim inside a single ```` ```lean ```` fence (`0` `sorry`, `0` custom `axiom`, `set_option autoImplicit false`, importing unmodified `ArtinHolomorphy` and `ExtendedRiemannHypothesis`).
   - Formalize cleanly:
     - The exact $A_5$ character-ring tensor decompositions ($\chi_{3a} \otimes \chi_{3a} = \mathbf{1} \oplus \chi_{3a} \oplus \chi_5$, $\chi_{3a} \otimes \chi_{3b} = \chi_4 \oplus \chi_5$, $\mathrm{Sym}^2 \chi_{3a} = \mathbf{1} \oplus \chi_5$, $\Lambda^2 \chi_{3a} = \chi_{3a}$),
     - The exact **minimum Brauer negative-coefficient mass theorem** for $\chi_{3a}$ in the $A_5$ induced-character lattice (exact linear-programming duality certificate proved in Lean!),
     - The exact **positive-definite Gram-matrix / Cauchy–Schwarz spectral lower bound** and exact `ArtinHolomorphy.Statement` implication for the tensor-product Euler factors of $\chi_{3a} \otimes \chi_{3a}$ (with genuine `HasProd`, zero constant-function cheat!), plus positive + negative witnesses!
