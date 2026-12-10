# Stage-B Wave 10 Campaign W10-04 (`6 Pro`, Pure Math + Exact Python): Wall 2 Decisive Attack on the Fermat Septic $X_7$ — Rigid Fuchsian ODE for Nonplanar Rational Sextics & Nonplanar Elliptic Quintics

## 0. Custody, Mode & Strict Pure-Mathematical Filter
- Attached archive: `statements_only.tar` (41 unmodified Lean `4.34.1` files; expected SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`). Verify the TAR SHA-256 first and inspect `FourTermEquation.lean`.
- **DO NOT spend time writing uncompiled Lean code in this run!** Deliver **deep pure mathematics + exact Python/SymPy/finite-field computations** aimed at **decisively settling** (proving impossibility OR finding a genuine characteristic-0 counterexample!) the last two surviving low-genus curve loci on the Fermat septic surface $X_7 : x_0^7 + x_1^7 + x_2^7 + x_3^7 = 0 \subset \mathbb{P}^3$. No `.lean` fence is required or expected.
- **No external network / tool bans:** NEVER run `lake`, `elan`, or `curl`; NEVER invoke external repo connectors; NEVER deliver `.zip` bundles.
- **Pure-Mathematical Filter Rule:** Only rigorous proofs, explicit counterexamples, exact algebraic/symbolic certificates, and verified finite-field/arithmetic computations count.

---

## 1. Exact Verified Starting Point After Wave 9 (`W9-06`, Kernel-Verified in Lean `4.34.1`)

`W9-06` (`1,709` lines, 191 kernel-verified theorems on Lean `4.34.1`) closed **every** remaining gap in the Wronskian divisibility argument for $X_7$ over any algebraically closed field $K$ of characteristic $0$:
- **All planar curves** on $X_7$ of genus $\le 1$ are classified (only the 147 Fermat lines — already handled by the off-line hypothesis `f_i^7 + f_j^7 ≠ 0`).
- **All nonplanar rational curves of degree $d \le 5$** on $X_7$ are **IMPOSSIBLE** (proved unconditionally, INCLUDING parametrizations with pairwise common roots: global coprimality suffices because common roots create EXTRA Wronskian vanishing $\ge 2$, giving $100 \le 99$ for $d = 5$!).
- **All nonplanar elliptic curves of degree $d \le 4$** on $X_7$ are **IMPOSSIBLE** (`W6-06`: Néron–Severi rank-91 / 147-line argument).
- **All nonplanar rational sextics ($d = 6$) with ANY repeated root or ANY common root** are **IMPOSSIBLE**: every surviving nonplanar rational sextic on $X_7$ MUST consist of four degree-6 homogeneous binary forms $f_0, f_1, f_2, f_3$ satisfying:
  1. $f_0^7 + f_1^7 + f_2^7 + f_3^7 = 0$, $f_i^7 + f_j^7 \ne 0$, linearly independent triple $(f_0^7, f_1^7, f_2^7)$.
  2. **24 simple, mutually disjoint zeros** on $\mathbb{P}^1$: $\mathrm{Squarefree}(f_0 f_1 f_2 f_3)$!
  3. **EXACT constant Wronskian / Hessian:**
     $$H(f_0^7, f_1^7, f_2^7) = 343 (f_0 f_1 f_2)^5 \det[B(f_0), B(f_1), B(f_2)] = c\, (f_0 f_1 f_2 f_3)^5, \qquad c \ne 0,$$
     equivalently in a full-degree affine chart ($\infty \notin Z(f_0 f_1 f_2 f_3)$):
     $$W(f_0^7, f_1^7, f_2^7) = 49 (f_0 f_1 f_2)^5 T(f_0, f_1, f_2) = c'\, (f_0 f_1 f_2 f_3)^5,$$
     and eliminating $f_3$ via $S = f_0^7 + f_1^7 + f_2^7 = -f_3^7$ gives the exact differential identity
     $$7 S T' - 5 T S' = 0 \quad \Longleftrightarrow \quad T(f_0, f_1, f_2)^7 = \kappa\, (f_0^7 + f_1^7 + f_2^7)^5 \quad (\kappa \ne 0).$$
  4. **Mod-29 arithmetic constraint (`W9-06`):** Every point of $X_7(\mathbb{F}_{29})$ satisfies a pairwise cancellation $x_i^7 + x_j^7 = 0$, so any $\mathbb{F}_{29}$-reduction of a surviving disjoint-root sextic has **ZERO $\mathbb{F}_{29}$-rational coordinate roots** (each $f_i \bmod 29$ has factor-degree partition in $\{(6), (4,2), (3,3), (2,2,2)\}$).

---

## 2. Pre-Flight Discovery: The Rigid 3rd-Order Fuchsian ODE for Surviving Rational Sextics!

We just verified the following remarkable exact structure in pre-flight symbolic algebra for ANY surviving nonplanar rational sextic $(f_0, f_1, f_2, f_3)$ in a full-degree affine chart ($\infty \notin Z(F)$ where $F(t) = f_0 f_1 f_2 f_3$, $\deg F = 24$, squarefree):

1. Let $L(y) = y''' + p_2(t) y'' + p_1(t) y' + p_0(t) y = 0$ be the unique monic 3rd-order linear ODE whose 3-dimensional solution space is $V = \mathrm{span}(f_0^7, f_1^7, f_2^7)$ (note $f_3^7 = -(f_0^7 + f_1^7 + f_2^7) \in V$ as well!).
2. Because $W(t) = c' F(t)^5$, we have **EXACTLY** $p_2(t) = -W'/W = -5 F'(t)/F(t)$.
3. At EVERY one of the 24 simple zeros $r_j$ of $F$, the local vanishing sequence of $V$ is $(0, 1, 7)$. The indicial polynomial is
   $$\lambda(\lambda - 1)(\lambda - 7) = \lambda(\lambda - 1)(\lambda - 2) - 5 \lambda(\lambda - 1) + 0\cdot \lambda + 0,$$
   AND because $V$ contains a solution of order $0$ ($y = 1 + O(z)$), the $z^{-2}$ pole of $p_0$ MUST ALSO VANISH!
4. Therefore **ALL THREE COEFFICIENTS HAVE ONLY SIMPLE POLES AT THE 24 ROOTS OF $F$**, and $L$ takes the astonishingly rigid polynomial form:
   $$\boxed{F(t)\, y''' - 5 F'(t)\, y'' + Q_1(t)\, y' + Q_0(t)\, y = 0}$$
   where:
   - $\deg F = 24$ (squarefree),
   - $\deg Q_1 = 22$ with exact leading coefficient $+4920$ (for monic $F$),
   - $\deg Q_0 = 21$ with exact leading coefficient $-68880$ (check at $\infty$: $(k-42)(k-41)(k-40) - [k(k-1)(k-2) - 120 k(k-1)] = 4920 k - 68880$, Fuchs sum $= 24(0+1+7) + (-42-41-40) = 69 = 3(25 - 2)$!),
   - **TRIVIAL MONODROMY** (all solutions are polynomials of degree $\le 42$ — zero logarithms at ALL 24 roots!), AND
   - **FOUR distinct 7th-power polynomial solutions** $f_0^7, f_1^7, f_2^7, f_3^7 \in V$ summing to $0$, whose zeros partition the 24 roots of $F$ into $6 + 6 + 6 + 6$!

---

## 3. Concrete Attack Tasks (Aim for Decisive Exclusion or Counterexample!)

### Task 1 (PRIMARY): Attack the Rigid Sextic System via the Fuchsian ODE, Plücker/Dual Curve, & Local Jet Obstructions
Analyze the exact polynomial ODE $F y''' - 5 F' y'' + Q_1 y' + Q_0 y = 0$ and the equivalent Wronskian system $H(f_0^7, f_1^7, f_2^7) = c (f_0 f_1 f_2 f_3)^5$ from **multiple independent algebraic-geometric angles** to determine whether ANY characteristic-0 solution exists:
1. **Local jet/no-log equations at the 24 roots of $F$:**
   - Substitute $y = f_k^7$ (and the order-0 / order-1 basis elements!) at each root $r$ of $f_k$.
   - Derive the EXACT closed-form expressions for $Q_1(r)$ and $Q_0(r)$ (and higher jet compatibilities at $z^6, z^7, z^8, \dots$) in terms of the derivatives of $F$ and $f_k$ at $r$!
   - **Count equations vs unknowns carefully!** Notice $(f_0, f_1, f_2, f_3)$ modulo $\mathrm{PGL}_2 \times \mathbb{G}_m$ has $28 - 4 = 24$ parameters, while $f_0^7 + f_1^7 + f_2^7 + f_3^7 = 0$ imposes $43$ homogeneous equations (or $42$ after scaling): expected dimension is $24 - 42 = -18$ (massively overdetermined!), AND the ODE no-log + degree-42 conditions impose huge additional algebraic constraints!
2. **Dual curve / Plücker / Riemann–Hurwitz / Schwarzian / Belyi-type rigidity:**
   - Consider the plane curve $C = \phi(\mathbb{P}^1) \subset \mathbb{P}^2$ given by $[f_0^7 : f_1^7 : f_2^7]$ (degree $D = 42$ in $\mathbb{P}^2$, with 4 coordinate lines $L_0, L_1, L_2, L_3$ where $L_3: X+Y+Z=0$, each meeting $C$ at 6 points with multiplicity **7**!).
   - What is the degree of the **dual curve** $C^\vee \subset (\mathbb{P}^2)^\vee$? Compute its EXACT Plücker invariants (degree $d^\vee$, cusps $\kappa$, flexes $i$, bitangents, nodes)!
   - **CHECK THIS CAREFULLY!** At each of the 24 coordinate zeros, the vanishing sequence is $(0, 1, 7)$: so $C$ is **unibranch smooth** (ramification $0$ on the tangent map, Wait: gap $(0, 1, 7)$ means tangent line meets $C$ with multiplicity $7$, so it is a **hyperflex of order $5$** and NOT a cusp!), and since $W$ has NO OTHER ZEROS, **$C$ HAS ZERO CUSPS AND ZERO OTHER FLEXES!!**
   - Plug $\kappa = 0$ and total flex weight $= 24 \times 5 = 120$ into the **Plücker formulas** for a rational plane curve of degree $d = 42$!!
     - WAIT: For a rational curve of degree $d = 42$ with $\kappa = 0$ cusps:
       - Dual degree: $d^\vee = 2(d - 1) - \kappa = 2(41) - 0 = 82$!
       - Total flex weight (inflections): $i = 3(d - 2) - 2\kappa = 3(40) - 0 = 120$! (EXACT MATCH with $24 \times 5 = 120$!!)
       - Now apply the **DUAL Plücker / Hurwitz / genus / bitangent / 6-fold tangent** constraints on $C^\vee$ (which has degree $82$ and **four 6-tuple points** corresponding to the 4 coordinate lines $L_0, L_1, L_2, L_3$, EACH of which is tangent to $C$ at 6 points with multiplicity 7 → in the dual $\mathbb{P}^2$, the 4 points $L_0^\vee, L_1^\vee, L_2^\vee, L_3^\vee$ are **6-branch singularities where each branch is a $(1, 6)$ cusp of type $(t^6, t^7)$!!**)!
       - **WAIT A SECOND!! CHECK THE GENUS / SINGULARITY CONTRIBUTION $\delta$ OF THOSE 4 POINTS ON $C^\vee$ OF DEGREE $82$!!**
         Compute $\delta$ of 6 smooth-or-cuspidal branches of type $(t^6, t^7)$ meeting at a single point $L_k^\vee \in C^\vee$, AND check whether $4 \times \delta(L_k^\vee)$ exceeds $\binom{82 - 1}{2} = 3240$ OR forces a contradiction via **Harnack / Bezout with a low-degree curve / linear system of cubics or quartics through the 4 points / adjoint curves of $C^\vee$**!!
   - **ALSO CHECK:** What about the **image curve $X \subset X_7 \subset \mathbb{P}^3$** of degree $d = 6$ (arithmetic genus $p_a$, lying on a quadric or cubic surface in $\mathbb{P}^3$, Castelnuovo bound, intersection with the 147 Fermat lines & the 21 plane-pencil conics/sextics, and **Cartan's second main theorem / Vojta / Noguchi–Winkelmann / Green–Griffiths jet differentials** on $X_7$)?!
   - **CRITICAL CHECK ON DEGREE-6 RATIONAL CURVES IN $\mathbb{P}^3$:** Every nonplanar curve $C_6 \subset \mathbb{P}^3$ of degree $6$ has $h^0(\mathcal{O}_{\mathbb{P}^3}(2)) = 10$, $h^0(\mathcal{O}_{\mathbb{P}^1}(12)) = 13$, $h^0(\mathcal{O}_{\mathbb{P}^3}(3)) = 20$, $h^0(\mathcal{O}_{\mathbb{P}^1}(18)) = 19$ → **EVERY nonplanar rational sextic in $\mathbb{P}^3$ lies on at least ONE CUBIC SURFACE $S_3 \subset \mathbb{P}^3$** (and possibly a quadric surface $Q_2$ if $C_6$ has bidegree $(1,5)$ or $(2,4)$ or $(3,3)$)!
     - Check ALL possible bidegrees on a smooth quadric or quadric cone first (can a smooth/singular rational sextic on $Q_2 \subset \mathbb{P}^3$ lie on $X_7$?!) AND analyze the intersection $S_3 \cap X_7$ (degree 21 curve containing $C_6$ with residual degree 15)!

### Task 2: Exact Mod-$p$ & Symbolic Search for Surviving Rational Sextics (and Obstructions!)
- Test small primes $p$ where $7 \nmid (p - 1)$ vs $7 \mid (p - 1)$ (remember mod $p = 29$, $X_7(\mathbb{F}_{29})$ has ZERO off-line points; what about $p = 43, 71, 113, 127$ or $p = 5, 11, 13, 17, 19, 23$?):
  - Check whether **ANY** prime $p \equiv 1 \pmod 7$ gives an even sharper obstruction than $p = 29$ (e.g., check $\#X_7^{\text{off-line}}(\mathbb{F}_p)$ for ALL primes $p \equiv 1 \pmod 7$ up to $p = 211$!).
  - Test **symmetric / dihedral / cyclic / $A_4$ / $S_3$-equivariant** ansätze for $(f_0, f_1, f_2, f_3)$ of degree 6 (both in char 0 via Groebner/resultant elimination and over $\mathbb{F}_p$): prove rigorously whether ANY nontrivial automorphism group $G \subset \mathrm{PGL}_2$ admits a nonplanar sextic on $X_7$!
  - Explicitly check the **Frobenius / positive-characteristic trap** from `W9-06` (e.g. char 13 had a conic; make sure any mod-$p$ check restricts to $p > 42$ or explicitly enforces $W \ne 0$ and the exact constant-Wronskian identity $H = c (f_0 f_1 f_2 f_3)^5$!).

### Task 3: Attack Nonplanar Elliptic Quintics ($g = 1, d = 5$) on $X_7$
Recall from `W9-06` that nonplanar elliptic quintics on $X_7$ split cleanly into TWO sub-cases:
1. **Smooth embedded elliptic quintics $E \subset \mathbb{P}^3$:**
   - `W9-06` proved $E$ lies on NO quadric, has 5 cubic generators (`0 → S(-5) → S(-4)^5 → S(-3)^5 → I_E → 0`), and has residual Wronskian section $R \in H^0(E, L)$ of degree **5** (at most 2 shared/repeated coordinate zero points with total residual cost $\le 5$).
   - **Attack:** Look at the **canonical/pluricanonical restriction + cubic ideal + 7th-power identity**!
     - On $E$, $L = \mathcal{O}_E(1)$ has $\deg L = 5$, so $h^0(E, L) = 5$ (embedding $E \hookrightarrow \mathbb{P}^4$ as an elliptic normal quintic, then projecting from a point $p_0 \in \mathbb{P}^4 \setminus E$ to $\mathbb{P}^3$!).
     - Therefore $f_0, f_1, f_2, f_3 \in H^0(E, L)$ span a 4-dimensional hyperplane $H_0 \subset H^0(E, L)$ (the sections vanishing at a point $p_0$ in $\mathbb{P}^4$, NOT on $E$), AND $f_0^7 + f_1^7 + f_2^7 + f_3^7 = 0$ holds in $H^0(E, L^7)$ (which has dimension $\deg(L^7) = 35$)!
     - **Even better — look at the 2-jets / Wronskian section $W \in H^0(E, L^{21})$ AND the 5 cubic generators $C_1, \dots, C_5 \in I_E(3)$:**
       - $X_7$ is a degree-7 surface containing $E$, so $x_0^7 + x_1^7 + x_2^7 + x_3^7 \in I_E(7)$ MUST lie in the ideal generated by the 5 cubics!
       - **Test explicitly** using the **elliptic normal quintic** in $\mathbb{P}^4$ (e.g., via $E[5]$-equivariant Heisenberg / Klein–Bianchi coordinates $X_i$ for $i \in \mathbb{Z}/5\mathbb{Z}$, or explicit Weierstrass $y^2 = x^3 + A x + B$ with $\deg 5$ divisor $5O$, where $H^0(E, \mathcal{O}(5O)) = \mathrm{span}(1, x, y, x^2, xy)$!!):
         - **HOLD ON — LOOK AT THAT BASIS `span(1, x, y, x², xy)` OF `H⁰(E, O(5O))`!!**
         - EVERY elliptic curve $E: y^2 = x^3 + Ax + B$ and EVERY degree-5 line bundle $L \cong \mathcal{O}(5O)$ (after translating the base point $O$ on $E$!) has $H^0(E, L) = \mathrm{span}(1, x, y, x^2, xy)$ — **THIS COVERS BOTH SMOOTH AND SINGULAR (CUSPIDAL/NODAL) GENUS-1 QUINTICS SIMULTANEOUSLY!!**
         - Let $f_k = c_{k,0} + c_{k,1} x + c_{k,2} y + c_{k,3} x^2 + c_{k,4} xy$ ($k = 0, 1, 2, 3$)!
         - Then $f_0^7 + f_1^7 + f_2^7 + f_3^7 \equiv 0 \pmod{y^2 - x^3 - Ax - B}$ gives **35 explicit polynomial equations** (degree $\le 17$ in $x$ for the $1$-part, degree $\le 15$ in $x$ for the $y$-part: $18 + 16 = 34$, wait: pole order $\le 35$ at $O$, so $35$ equations: pole orders $0, 2, 3, 4, \dots, 35$!) in only **$(4 \times 5 - 1 - 1) + 1 = 19$ effective parameters**!
         - **Look at the leading pole orders at $O$ ($x \sim t^{-2}$, $y \sim t^{-3}$, $xy \sim t^{-5}$):**
           - If the $xy$-coefficients $c_{k,4}$ are NOT all zero, analyze the top pole orders $35, 34, 33, 32, 31, 30, 29, 28, \dots$! (Note: $f_k$ has pole order $5$, wait: $f_k = c_{k,4} t^{-5} + c_{k,3} t^{-4} + c_{k,2} t^{-3} + c_{k,1} t^{-2} + c_{k,0} + O(t)$ — **MISSING THE $t^{-1}$ TERM!!**).
           - Check what the **Weierstrass gap (no $t^{-1}$ term!)** + the $L$-Wronskian residual $\deg R = 5$ + the **quadric-containing singular quintic** case (`W9-06`'s cuspidal quintic `[1:x:y:xy]` on `z₀z₃ - z₁z₂ = 0`) force!
2. **Singular geometric-genus-1 quintics** (e.g. lying on a quadric $Q_2 \subset \mathbb{P}^3$):
   - A degree-5 curve on a smooth quadric $Q_2 \cong \mathbb{P}^1 \times \mathbb{P}^1$ of bidegree $(a, b)$ with $a + b = 5$ and $p_a = (a-1)(b-1) \ge 1$ MUST have bidegree **$(2, 3)$** ($p_a = 2$, so a geometric genus-1 quintic on $Q_2$ has exactly ONE node or ONE cusp on $Q_2$!).
   - On a quadric cone, `W9-06` showed $a = 2, p_a = 2$ (again ONE node or ONE cusp!).
   - **Can ANY $(2, 3)$ curve on a smooth quadric or quadric cone lie on $X_7$?!** Test explicitly using the exact parametrization `[1 : x : y : xy]` (and general projections of $H^0(E, 5O)$ with a linear relation on $Q_2$)!

### Task 4: Sharp Status Synthesis for `FourTermEquation` at $N = 7$
- Clearly separate what you **PROVED**, what you **COMPUTED** (with exact scripts & results), and any residual open locus (with exact equations/dimension/invariants).
- Note explicitly whether ANY characteristic-0 counterexample to `FourTermEquation.Statement` was found or excluded, and state the single sharpest next-step attack if any case survives!

---

## 4. Deliverable Format
- Verify TAR SHA-256 first and confirm all 41 archive files remain unchanged.
- Present rigorous proofs, exact algebraic identities, and reproducible Python/SymPy computational tables. No uncompiled Lean file needed.
