# Wave 6 Research Attack `W6-06` — Fermat Septic Non-Planar Curves (`X_7`), Zilber–Pink `WellDefined` Foundations, & Explicit Dim-1 `HeightConjecture`

## Context & Verified Starting Point
You have the attached `statements_only.tar` (`41` Lean 4 statement files for Levent Alpöge & colleague's Dec 8 arithmetic framework). Our just-completed 15-file deep audit (`DirectArrow_Fable_RemainingArchive.lean`, `54` public `[lean-direct]` theorems, `0` warnings, `leanchecker -v` exit `0`, plus `9,829/9,829` exact Python assertions) isolated **three high-leverage open mathematical targets**:
1. **Fermat Septic $X_7 : x_0^7 + x_1^7 + x_2^7 + x_3^7 = 0 \subset \mathbb{P}^3$ (`FourTermEquation.lean` at `N = 7`):**
   - `FourTermEquation.OffLines` (`7 ≤ N → N ≠ 8`) implies that $X_7$ carries **no irreducible curve of geometric genus $\gamma \le 1$ other than its 147 lines**.
   - Via the exact Wronskian identity $(N - 8)d = 6\gamma - 6 - 2e - s_2 - R$, we ALREADY proved:
     - Every **planar** curve of geometric genus $\le 2$ on $X_7$ is one of the 147 lines (exact census of all `7,169` planes in $\mathbb{Z}[\omega]$, max 15 nodes; the only splittings are 3 lines + smooth genus-3 quartic);
     - Any non-planar rational curve ($\gamma = 0$) on $X_7$ off the lines has degree $d \ge 6$;
     - Any non-planar elliptic curve ($\gamma = 1$) on $X_7$ off the lines has degree $d = 2e + s_2 + R \ge 4$ with $W(x_0^7, x_1^7, x_2^7) = \omega \prod_{i=0}^3 x_i^5$ ($\omega \in H^0(C, \mathcal{O}_C(1))$ cutting out the excess divisor!), and every degree-$4$ complete intersection of two quadrics with **Klein four-group symmetry** ($x_0 \leftrightarrow x_2, x_1 \leftrightarrow x_3$) degenerates to 4 lines!
   - **Open Frontier:** Eliminate (or construct!) **general non-planar elliptic quartics** ($Q_1 = Q_2 = 0$ in $\mathbb{P}^3$ WITHOUT Klein-four symmetry!), **higher-degree elliptic curves** (contact degree $\delta \ge 2$ on $\Pi = \{y_0+y_1+y_2+y_3=0\}$), and **non-planar rational sextics** ($d \ge 6$) on $X_7$!
2. **Zilber–Pink `WellDefined` Clauses (`ZilberPinkConjecture.lean` & `ZilberPinkHeights.lean`):**
   - Our kernel-verified Lean `4.34.1` module just proved TWO major collapses:
     - `ZilberPinkConjecture.Statement` is **equivalent** to its two `EffectiveBound`s plus its pure and mixed **`WellDefined`** clauses (all 4 finiteness clauses — optimal AND atypical, pure AND mixed — are derived!);
     - `ZilberPinkHeights.Statement` + **`PureShimura.WellDefined`** implies ALL of `PureShimura.ZilberPink` (`AtypFinite` is NOT missing!).
   - **Open Frontier:** The `WellDefined` clauses (`PureShimura.WellDefined` at L97 and the mixed well-definedness clauses in `ZilberPinkConjecture.lean`) are now the **ONLY** foundational gap left in the Zilber–Pink web! Are they unconditionally true theorems of Shimura-variety / Baily–Borel geometry under the archive's literal definitions, OR do the archive's exact Lean definitions of `Closed`, `Subvariety`, `chains`, `krullDimension`, `Special`, `defect` contain a subtle edge case or genuine obstruction?
3. **Dimension-1 `HeightConjecture` Explicit Constants & Dimension-2 Abelian Surfaces (`HeightConjecture.lean` & `AbcInequalityFields.lean`):**
   - We proved on paper that `AbcInequalityFields.SharpInequalityFixedDegree` implies the elliptic-curve (`dim = 1`) inequality of `HeightConjecture.StableHeightWith` with sharper slope $\frac{1}{2} + \frac{1}{2(n+1)}$ via $K(E[2])$, **up to one unspecified absolute constant and without re-deriving `HeightConjecture.lean`'s literal encoding of `stableHeight`**!

## Strict Gate-A v3 Specification & Sandbox Rules (Mandatory)
- **NO uncoupled abstract proxy structs:** Every Lean theorem MUST bind strictly to unmodified `statements_only/` types (`FourTermEquation`, `ZilberPinkConjecture`, `ZilberPinkHeights`, `HeightConjecture`, `AbcInequalityFields`) OR concrete Mathlib objects (`Polynomial`, `MvPolynomial`, `Matrix`, `Rat`, `Real`, `Complex`, `Fin`). Any modular `[lean-helper]` lemma MUST include nontrivial positive AND negative witnesses in the same file.
- **Pure mathematical truth only:** Back every claim with rigorous algebraic proofs and Python/SymPy/mpmath verifications.
- **Offline sandbox rules:** Python/SymPy/mpmath available; NO `lean`/`lake` binary, NO internet access, NO `.zip`. Always include **ONE complete standalone inline fenced ```` ```lean ```` file verbatim** in your response!

## Concrete Research Targets (Attack ALL THREE Parts Deeply)

### Part I — Non-Planar Curves of Genus $\le 1$ on the Fermat Septic $X_7$ (`FourTermEquation.lean` at `N = 7`)
1. **General Non-Planar Elliptic Quartics ($Q_1 = Q_2 = 0 \subset X_7$, NO Klein-4 Symmetry):**
   - A smooth space elliptic quartic $E = \{Q_1 = Q_2 = 0\} \subset \mathbb{P}^3$ lies on $X_7$ iff $x_0^7 + x_1^7 + x_2^7 + x_3^7 = A_5 Q_1 + B_5 Q_2$ for quintics $A_5, B_5$.
   - Use **two sharp structural constraints** simultaneously:
     (a) The Wronskian identity $W(x_0^7, x_1^7, x_2^7) = \omega \prod_{i=0}^3 x_i^5$ gives a **distinguished hyperplane $\omega = 0$** intersecting $E$ in the exact excess divisor $2e + s_2 + R = 4$! Enumerate ALL finitely many partition types $(e, s_2, R)$ with $2e + s_2 + R = 4$:
         - $(e=0, s_2=0, R=4)$ (generic hyperplane sections — all 4 coordinate planes meet $E$ in 4 distinct points, zero collisions);
         - $(e=0, s_2=1..4)$ (coordinate-axis / line intersections);
         - $(e=1, s_2 \le 2)$ (tangent coordinate hyperplane);
         - $(e=2, s_2 = 0, R = 0)$ (flex / double tangency).
     (b) Diagonalizing the pencil $\lambda Q_1 + \mu Q_2$ in $\mathbb{P}^3$ (`4` singular quadric cones in the pencil, simultaneous diagonal coordinates $y_0^2 + y_1^2 + y_2^2 + y_3^2 = 0$ and $\sum c_i y_i^2 = 0$ for any smooth space quartic!) — **NOTE THIS KEY FACT:** EVERY smooth complete intersection of two quadrics in $\mathbb{P}^3$ IS invariant under a Klein four-group in SOME projective coordinates $y_i = \sum M_{ij} x_j$ (its 2-torsion translation group!), only NOT necessarily aligned with the coordinate axes $x_0, x_1, x_2, x_3$!
   - Test explicitly in Python/SymPy (both symbolically via ideal membership / Hilbert function / Gröbner / Plücker–Wronskian constraints and via exact algebraic geometry of `E \to \Pi` of contact degree $\delta = 4$ — e.g., can a plane curve of degree $28$ with $4$ contact divisors of order $7$ exist of genus $1$?) whether ANY smooth elliptic quartic $E \subset X_7$ exists, OR prove a structural elimination theorem (or find an explicit counterexample refuting `FourTermEquation` at `N = 7`!!).
2. **Non-Planar Rational Sextics ($d = 6, \gamma = 0$) on $X_7$:**
   - By the exact Wronskian identity $(7 - 8) d = -6 - 2e - s_2 - R \implies d = 6 + 2e + s_2 + R$, a rational sextic ($d = 6$) MUST satisfy **$e = s_2 = R = 0$**!!
   - Look how insanely rigid **$e = s_2 = R = 0$** is for a degree-$6$ map $\phi = [f_0 : f_1 : f_2 : f_3] : \mathbb{P}^1 \to X_7$:
     - Each $f_i(t)$ is a **squarefree** degree-$6$ polynomial (`e = 0`);
     - The four polynomials $f_0, f_1, f_2, f_3$ are **pairwise coprime** (`s_2 = 0`);
     - The Wronskian $W(f_0^7, f_1^7, f_2^7)$ equals $c \cdot (f_0 f_1 f_2 f_3)^5$ with **NO extra zeros** (`R = 0`), meaning $W(f_0, f_1, f_2)$? Wait: compute the EXACT reduced polynomial Wronskian identity $W(f_0^7, f_1^7, f_2^7) = 7^2 (f_0 f_1 f_2)^5 \cdot \widetilde{W}(f_0, f_1, f_2)$ — since $\sum f_i^7 = 0$, $f_3^5$ MUST divide $\widetilde{W}(f_0, f_1, f_2)$, which has degree $3\cdot 6 - 3$? Wait: $\deg W(f_0^7, f_1^7, f_2^7) = 3(42) - 6 = 120 = 5 \cdot (6 + 6 + 6 + 6) = 120$!!
     - **STOP AND COMPUTE THAT!!** Using $\deg f_i = 6$, $e = s_2 = R = 0$ gives an **EXACT polynomial differential identity** $\det(f_i, f_i', f_i'') \text{-type} = c f_3^5$ (with exact degree match $30 = 5\cdot 6$!). Analyze this exact rigid system in Python/SymPy (compare with Mason–Stothers / ABC for polynomials over $\mathbb{C}[t]$ and known degree-6 rational curves on Fermat surfaces — e.g., check if a rational sextic exists on $X_7$ or is ruled out by exact polynomial-ABC / Brownawell–Masser / Zannier–Davenport bounds!! Remember Voloch / Brownawell–Masser for 4-term polynomial $S$-unit equations: $\deg f_i \le \frac{1}{2}(n-1)(n-2)(|S|-2)$ gives $d \cdot 7 \le 3 (4d - 2) \implies 7d \le 12d - 6 \implies 5d \ge 6$ — so test the EXACT sharper derivative / syzygy / Belyi constraints at $d = 6$!).

### Part II — Exact Audit of `PureShimura.WellDefined` & `MixedShimura.WellDefined` (`ZilberPinkConjecture.lean`)
Inspect lines 1–315 of `ZilberPinkConjecture.lean` in `/mnt/data/statements_only.tar` line-by-line!
1. Extract the EXACT Lean definitions of `PureShimura.WellDefined` (`L97`) and the mixed well-definedness conjuncts in `MixedShimura.ZilberPink` (`L241`) / `ZilberPinkConjecture.Statement` (`L310`).
2. Check EVERY sub-clause mathematically AND formally against the archive's literal definitions of `hermitianDomain`, `Closed`, `Subvariety`, `chains`, `krullDimension`, `Special`, `defect`:
   - (a) **Finite Krull dimension / Noetherianity of `Closed` sets cut out by `forms`:** Does `PureShimura.chains` really stay bounded above by `complexDimension L J₀`, or could a degenerate datum $(L, J_0, \Gamma)$ break `WellDefined`? Check the exact hypotheses on $(L, J_0, \Gamma)$ in `PureShimura.WellDefined` (`Small`, `Arithmetic`, `IsFrame`, etc.)!
   - (b) **Existence of least special set (`∃ S, Special S ∧ W ⊆ S ∧ ...`) and finiteness/intersection properties of `Special` sets (`domain U`):** Because `Special` is defined via `ℚ`-submodules `U : Submodule ℚ (Fin n → ℚ)` (`domain U`), check whether arbitrary intersections of `Special` sets are `Special` (or finite unions of `Special` sets) and whether every `Subvariety W` lies in a unique minimal `Special` set!
   - (c) **Exact Verdict:** Classify EACH sub-clause of `PureShimura.WellDefined` and `MixedShimura.WellDefined` as:
     - `PROVABLE-FROM-MATHLIB-CLASSICAL` (give the exact proof blueprint + formalize any pure-algebra/order sub-clauses in Lean `4.34.1`!),
     - `REQUIRES-BAILY-BOREL-ANALYTIC-INPUT` (pin down the exact classical theorem needed), OR
     - `EDGE-CASE-COUNTEREXAMPLE` (if any quantifier in `ZilberPinkConjecture.lean` allows a degenerate datum violating `WellDefined` — exhibit the explicit counterexample!).

### Part III — Explicit Constants for Dimension-1 `HeightConjecture` (`AbcInequalityFields` ⇒ `HeightConjecture`) & Dimension-2 Test
Inspect `HeightConjecture.lean` (especially `stableHeight`, `StableHeightWith`, `StableNeronHeightWith`, `DegreeIsStable`, `SlopeSharp`) and `AbcInequalityFields.lean` in `/mnt/data/statements_only.tar`:
1. **Exact Decoding of `HeightConjecture.lean`'s `stableHeight`:** Compute the exact comparison constant $C_0$ between `HeightConjecture.lean`'s literal `stableHeight` for a dimension-$1$ abelian variety (elliptic curve $E / K$) and the standard Faltings / naive $j$-invariant height $\frac{1}{12} h(j(E))$ via $K(E[2])$ (closing the exact constant gap left open in Fable's Section 5.2!).
2. **Exact Constant Verification:** Verify in Python/SymPy whether `AbcInequalityFields.SharpInequalityFixedDegree` implies `HeightConjecture.StableHeightWith` for $g = 1$ with the **EXACT** printed constants of `HeightConjecture.lean` (or quantify the exact constant comparison!).
3. **Dimension-2 Abelian Surfaces Test (`g = 2`):** Test whether `AbcInequalityFields` alone can imply `HeightConjecture` for $g = 2$ (specifically comparing products $E_1 \times E_2$ vs. genuinely simple Jacobians of genus-$2$ curves $y^2 = f_6(x)$ where Igusa invariants $J_2, J_4, J_6, J_{10}$ replace a 3-term sum!).

### Part IV — Complete Standalone Lean `4.34.1` Deliverable (`Wave6_Septic_ZilberPink_HeightDim1.lean`)
Provide **ONE complete, self-contained, zero-`sorry`, zero-warning Lean `4.34.1` (`Mathlib v4.34.1`) file** verbatim inside a single ```` ```lean ```` fenced block (`set_option autoImplicit false`, `set_option maxHeartbeats 1600000`), importing `Mathlib` and unmodified `FourTermEquation`, `ZilberPinkConjecture`, `ZilberPinkHeights`, `HeightConjecture`, `AbcInequalityFields`:
- Formalize the exact Wronskian degree/excess identity consequences for `N = 7` (`d = 6 + 2e + s₂ + R` for $\gamma = 0$, forcing $e = s_2 = R = 0$ at $d = 6$, and $d = 2e + s_2 + R$ for $\gamma = 1$) + your exact algebraic identities from Part I;
- Formalize any unconditionally provable sub-clauses (or edge-case counterexample!) of `PureShimura.WellDefined` / `OptimalSubvarieties` directly against unmodified `ZilberPinkConjecture.lean`;
- Formalize the exact slope comparison $\frac{1}{2} + \frac{1}{2(n+1)} < \dots$ and explicit numerical constant inequalities connecting `AbcInequalityFields` and `HeightConjecture` directly against the unmodified archive definitions!

End the Lean file with `#print axioms` on every major theorem, and follow the Lean fence with a brief list of any Mathlib `v4.34.1` lemma names to verify on host compile.
