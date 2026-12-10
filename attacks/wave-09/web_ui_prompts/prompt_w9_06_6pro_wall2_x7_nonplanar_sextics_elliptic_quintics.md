# Wave 9 Batch 2 — W9-06: Wall 2 Breakthrough — Nonplanar Rational Sextics & Nonplanar Elliptic Quintics on the Fermat Septic $X_7$ (`FourTermEquation.lean` at $N = 7$)

You are attached to the unmodified December 8, 2026 `statements_only.tar` archive (SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Hard Constraints
1. **Unmodified archive only:** Verify the attached TAR's SHA-256 (`fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`) and leave all 41 extracted `.lean` files byte-for-byte untouched.
2. **NO external network/repo actions:** Do NOT run `lake`, `elan`, or `curl`, do NOT invoke any external repository connector, and do NOT emit `.zip` bundles.
3. **Inline Lean delivery:** Include ONE complete, self-contained, closed ```` ```lean ```` block for `Wave9_Wall2_FermatSeptic_NonplanarSextics_And_EllipticQuintics.lean` at the end of your reply. Use `set_option autoImplicit false`, `set_option relaxedAutoImplicit false`, and `set_option maxHeartbeats 1600000` (NEVER `maxHeartbeats 0`). Zero `sorry`, zero `admit`, zero custom `axiom`, and never reference `*.statement`.
4. **Honesty & Pure-Mathematical Filter Rule:** Only proofs, counterexamples, exact computations, and proved obstructions count. If you find an explicit counterexample (a genuine nonplanar rational sextic or elliptic quintic on $X_7$ off the 147 Fermat lines — which would REFUTE `FourTermEquation.Statement` over $\overline{\mathbb{Q}}$!), verify it algebraically to 100% certainty and formalize it in Lean! If instead you prove exclusion (or new algebraic/Wronskian/cohomological/finite-field obstructions narrowing the locus), state exact theorems and exact remaining open boundaries honestly.

---

## Context: Exact State of Wall 2 (`FourTermEquation.lean` at $N = 7$)

In unmodified `FourTermEquation.lean`, `Statement` asserts `OffLines`: for every number field $F$, every $N \ge 7$ with $N \ne 8$, and every $c, x : \mathrm{Fin}\,4 \to F$ with $c_i \ne 0$, $\sum_i c_i x_i^N = 0$, and no two-term cancellation $c_i x_i^N + c_j x_j^N \ne 0$, `HeightLe 29 N c x` holds.

Notice that if the complex Fermat septic surface
$$X_7 : x_0^7 + x_1^7 + x_2^7 + x_3^7 = 0 \subset \mathbb{P}^3$$
contains ANY irreducible curve $C \subset X_7$ over $\overline{\mathbb{Q}}$ of geometric genus $g(C) \le 1$ NOT contained in the $3 \cdot 7^2 = 147$ complex Fermat lines (i.e., $x_i^7 + x_j^7 = 0$ for some pair $i \ne j$), then passing to a finite number field $F$ where $C(F)$ is infinite (every $\mathbb{P}^1$ or positive-rank elliptic curve over some number field $F$) produces infinitely many off-line $F$-points of unbounded height, **contradicting `FourTermEquation.Statement` at $N = 7$**!

Previous waves (`W7-03`, `W8-05`) have ALREADY established:
- **Ruled out completely on $X_7$:**
  - All curves of degree $d \le 4$ off the 147 Fermat lines (rational & elliptic quartics excluded, including all nonplanar elliptic quartics!).
  - All planar curves of degree $d = 5$ (no integral plane quintic lies on $X_7$).
  - All planar rational and planar elliptic sextics (every integral plane sextic on $X_7$ has geometric genus $g \in \{6, 8, 10\}$; smooth genus-10 plane sextics DO exist when a plane cuts $X_7$ in a Fermat line plus a residual smooth sextic!).
  - Dihedral 5-parameter degree-6 family (`170,528,035` finite-field tuples checked, `0` hits), 2-parameter $S_4$ family, and coordinate binomial quadric families.
- **THE EXACT TWO REMAINING DECISIVE LOW-DEGREE LOCI ON $X_7$:**
  1. **Unrestricted nonplanar rational sextics** ($g = 0, d = 6$): coprime binary sextics $f_0, f_1, f_2, f_3 \in K[u, v]$ of degree $\le 6$ spanning a 4-dimensional subspace of $H^0(\mathbb{P}^1, \mathcal{O}(6))$ with $f_0^7 + f_1^7 + f_2^7 + f_3^7 = 0$ and no two-term cancellation $f_i^7 + f_j^7 = 0$.
  2. **Unrestricted nonplanar elliptic quintics** ($g = 1, d = 5$): smooth genus-1 curves $E \to X_7 \subset \mathbb{P}^3$ embedded nondegenerately with degree $5$ (note $E$ lies on no quadric if $h^0(\mathcal{I}_E(2)) = 0$ or on a unique quadric? Actually for a smooth elliptic quintic $E \subset \mathbb{P}^3$, check $h^0(\mathbb{P}^3, \mathcal{O}(2)) = 10 = h^0(E, \mathcal{O}(10))$: by Riemann–Roch, does a nondegenerate elliptic quintic EVER lie on a quadric, or is $E$ a complete intersection of NO quadrics and 5 cubics, cut out by a $5 \times 5$ Pfaffian?!).

---

## Mission: Decisive Attack on Nonplanar Rational Sextics & Nonplanar Elliptic Quintics on $X_7$

### Part 1: 4-Term 7th-Power Wronskian Rigidity & Degree-3 / Degree-5 Quotient Analysis
1. **Exact $3 \times 3$ Wronskian identity:** For ANY four polynomials $f_0, f_1, f_2, f_3 \in K[t]$ (char $K = 0$ or char $K \nmid 42$) satisfying $f_0^7 + f_1^7 + f_2^7 + f_3^7 = 0$:
   - Prove the exact factorization of the $3 \times 3$ Wronskian $W(f_0^7, f_1^7, f_2^7) = 49 (f_0 f_1 f_2)^5 \cdot \widetilde{W}(f_0, f_1, f_2)$ where $\widetilde{W}$ is an explicit homogeneous polynomial in $f_i, f_i', f_i''$, AND prove $W(f_0^7, f_1^7, f_2^7) = -W(f_0^7, f_1^7, f_3^7)$, so when $f_i$ are pairwise coprime, **`(f_0 f_1 f_2 f_3)^5 ∣ W(f_0^7, f_1^7, f_2^7)`**!
   - **Check what happens when $\gcd(f_i, f_j) \ne 1$ (common roots of pairs/triples, still globally coprime $\gcd(f_0, f_1, f_2, f_3) = 1$)!** Prove the EXACT local valuation of $W(f_0^7, f_1^7, f_2^7)$ at a root $t_0$ where $k \in \{1, 2, 3\}$ of the $f_i$ vanish with multiplicities $m_i$:
     - Note if 2 of the $f_i$ vanish at $t_0$ (say $f_0(t_0) = f_1(t_0) = 0$), then $f_2(t_0)^7 + f_3(t_0)^7 = 0$ (intersection with a Fermat line!), and check whether $(t - t_0)$ STILL divides $W$ to order $\ge 5(m_0 + m_1 + m_2 + m_3) - \text{defect}$! Compute the EXACT worst-case valuation deficit!
   - **Degree count for nonplanar rational sextics ($d = 6$, $g = 0$):**
     - $\deg W(f_0^7, f_1^7, f_2^7) \le 3 \cdot 42 - 3 = 123$ (in projective binary forms, homogeneous degree $21 d - 6 = 120$! Check the exact homogeneous degree of the binary $3 \times 3$ Wronskian of three binary forms of degree $7d = 42$: it is $3 \cdot 42 - 6 = 120$!!).
     - **HOLD EVERYTHING — CHECK THAT NUMBER!!**
       - For THREE homogeneous binary forms $F_0, F_1, F_2 \in K[u, v]_{42}$ of degree $42$:
         The $3 \times 3$ binary Wronskian (matrix of 2nd-order partial derivatives $\partial_u^2 F_i, \partial_u \partial_v F_i, \partial_v^2 F_i$, or equivalently $W_{\text{hom}}(F_0, F_1, F_2)$) has homogeneous degree **`3 * 42 - 6 = 120`**!!
       - Meanwhile, **$(f_0 f_1 f_2 f_3)^5$ ALREADY HAS HOMOGENEOUS DEGREE `5 * (4 * 6) = 120`!!**
       - **WAIT A SECOND!! `120 = 120`!! ZERO SLACK!!**
       - THAT MEANS IF $f_0, f_1, f_2, f_3$ ARE PAIRWISE COPRIME BINARY SEXTICS WITH $f_0^7 + f_1^7 + f_2^7 + f_3^7 = 0$ AND $W(f_0^7, f_1^7, f_2^7) \ne 0$, THEN:
         $$W_{\text{hom}}(f_0^7, f_1^7, f_2^7) = c \cdot (f_0 f_1 f_2 f_3)^5 \quad (c \in K^\times \text{ CONSTANT!!})!!$$
       - **VERIFY THIS!!** Check:
         1. Exact degree of $W_{\text{hom}}(F_0, F_1, F_2)$ (is it $3D - 6$ for $3 \times 3$ Wronskian of degree-$D$ binary forms? Check with $D = 2$: $\partial_{uu}, \partial_{uv}, \partial_{vv}$ of $u^2, uv, v^2$ has degree $0 = 3(2) - 6$! YES!! Check with $F_i = f_i^7$: each row is $7 f_i^5 (6 (f_i')^2 + f_i f_i'')$ in $u, v$, so factor out $f_i^5$ from each row → residual determinant has degree $3(2d - 2) = 6d - 6$, PLUS the factor $(f_0 f_1 f_2)^5$ of degree $15d$, total $21d - 6 = 120$ for $d = 6$!!).
         2. **AND WHAT ABOUT NONPLANAR RATIONAL QUINTICS ($d = 5$)?!** For $d = 5$: $21(5) - 6 = 99 < 100 = 20(5)$!! Does that INSTANTLY RULE OUT ALL PAIRWISE-COPRIME NONPLANAR RATIONAL QUINTICS ON $X_7$?! Check common roots too!
         3. **AND FOR NONPLANAR RATIONAL SEXTICS ($d = 6$, $120 = 120$):**
            - If pairwise coprime: $W_{\text{hom}} = c \cdot (f_0 f_1 f_2 f_3)^5$ forces EVERY root of $f_i$ to be SIMPLE (otherwise $f_i$ contributes even higher multiplicity to $W_{\text{hom}}$! Check exact multiplicity when $f_i$ has a double root: $\operatorname{ord}(f_i^7) = 14$, derivative orders $13, 12$, so $W$ gets $12$ instead of $10$, i.e. $+2 > 0$, IMPOSSIBLE if pairwise coprime!!).
            - AND at every root $\alpha$ of $f_3$, $f_3(\alpha) = 0 \implies f_0(\alpha)^7 + f_1(\alpha)^7 + f_2(\alpha)^7 = 0$; combined with the **constant quotient** $W_{\text{hom}} = c \cdot (f_0 f_1 f_2 f_3)^5$, analyze whether this overdetermined system has ANY solution (either prove complete exclusion of pairwise-coprime nonplanar rational sextics AND analyze the common-root cases where $C$ hits Fermat lines, OR discover an explicit solution!).
         4. **AND FOR NONPLANAR ELLIPTIC QUINTICS ($g = 1, d = 5$):**
            - On a smooth elliptic curve $E$ ($K_E \cong \mathcal{O}_E$), the $3 \times 3$ Wronskian of $f_0^7, f_1^7, f_2^7 \in H^0(E, L^{\otimes 7})$ (where $\deg L = 5$) is a section of $L^{\otimes 21} \otimes K_E^{\otimes 3} \cong L^{\otimes 21}$, of degree **`21 * 5 = 105`**!
            - If $f_0, f_1, f_2, f_3$ have disjoint zero loci, $(f_0 f_1 f_2 f_3)^5$ has degree **`20 * 5 = 100`**, leaving a degree-**5** residual divisor $R \in |L|$ (`105 - 100 = 5`)!
            - Analyze both the Wronskian residual $R \in |L|$ AND the **5-dimensional space of cubics / Pfaffian resolution** of an elliptic quintic in $\mathbb{P}^3$ (and check if an elliptic quintic can lie on a quadric — NO, a smooth nondegenerate elliptic quintic in $\mathbb{P}^3$ lies on NO quadric because $C \subset Q$ of type $(a, b)$ with $a+b=5$ has arithmetic genus $(a-1)(b-1) \in \{0, 2\}$, NEVER $1$, and on a quadric cone $p_a \in \{2, \dots\}$! Prove this cleanly!).

### Part 2: Exact Symbolic/Computational & Finite-Field Certificates
- Write and run fast exact Python/SymPy checks (pure math, exact arithmetic) to:
  1. Verify the exact $3 \times 3$ homogeneous binary Wronskian identity $W_{\text{hom}}(f_0^7, f_1^7, f_2^7) = 343 \cdot (\text{exact factor}) \cdot (f_0 f_1 f_2)^5 \cdot \widetilde{W}(f_0, f_1, f_2)$ AND verify $W_{\text{hom}}(f_0^7, f_1^7, f_2^7) + W_{\text{hom}}(f_0^7, f_1^7, f_3^7) = 0$ whenever $f_0^7 + f_1^7 + f_2^7 + f_3^7 = 0$.
  2. Compute exact valuation bounds at multiple roots and common roots ($\gcd(f_i, f_j) \ne 1$) for both $d = 5$ and $d = 6$, proving whether ANY nonplanar rational quintic ($d = 5$) can survive with common roots!
  3. Test the constant-Wronskian system $W_{\text{hom}}(f_0^7, f_1^7, f_2^7) = c (f_0 f_1 f_2 f_3)^5$ symbolically (e.g. via logarithmic derivatives / Gröbner / resultant / small-prime reduction mod $p \in \{11, 13, 17, 29\}$) to settle or sharply bound pairwise-coprime nonplanar rational sextics!
  4. Audit the **exact link to `FourTermEquation.lean`**: prove directly against `FourTermEquation.Arithmetic.PlaneOctic.OffLines` and `HeightLe` that the existence of ANY nonconstant morphism $\mathbb{P}^1 \to X_7$ over a number field $F$ whose image is not contained in the 147 Fermat lines produces a contradiction to `FourTermEquation.Statement` (or prove the exact height growth $\logHeight(f(t)) = d \cdot \logHeight(t) + O(1)$ vs `HeightLe 29 7 c x`!)!

### Part 3: Lean 4.34.1 Module (`Wave9_Wall2_FermatSeptic_NonplanarSextics_And_EllipticQuintics.lean`)
Import ONLY `Mathlib` and `FourTermEquation`. Formalize cleanly:
1. Direct `[lean-direct]` theorems on unmodified `FourTermEquation.Arithmetic.PlaneOctic.{OffLines, HeightLe}` (including the exact height-growth obstruction: if a curve over $F$ has infinitely many off-line points of unbounded `logHeight`, then `FourTermEquation.Statement` fails! Plus explicit nonvacuity / Fermat-line cancellation controls).
2. The exact algebraic $3 \times 3$ polynomial Wronskian factorization for 7th powers ($f_0^7 + f_1^7 + f_2^7 + f_3^7 = 0 \implies (f_0 f_1 f_2)^5 \mid W$ and $f_3^5 \mid W$), exact homogeneous degree $21 d - 6$, exact multiple-root excess theorem, and complete exclusion of pairwise-coprime nonplanar rational quintics ($d = 5$: $99 < 100$) plus every proven sextic / elliptic-quintic exclusion or obstruction!
3. Every public theorem audited with `#print axioms`.
