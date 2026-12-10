# Wave 8 (`W8-01`) — Reading K′ (`TwistedLattice` Intrinsic Realizability Without Theorem C) & Inert/Supersingular Prime Divisibility on $E: y^2 = x^3 - 2x$

You have the attached December 8, 2026 Lean archive (`statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Background and Exact Source Facts Established to Date

A direct source-code anatomy of the November `grh-lean` repository (`lsernau/grh-lean`, commit `72fead10`, 803 modules, 477,124 lines) against December's `SharpMordellConjecture.lean` settled four architectural questions and sharply refocused Wall 1:

1. **Extrinsic integrality & Theorem C bottleneck (Reading K refuted):**
   In November's `star_inequality : D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5`, the lattice `D.targetLattice : TwistedLattice D.targetForms D.MFoldTwist` is **not** a pole-order or one-point jet filtration. Its vector space `D.targetForms` consists of algebraic automorphic forms on a definite unitary group over $E = K(\zeta)$, and integrality is defined **extrinsically** through all $m$-fold anticyclotomic twists: $y$ is integral at $\iota \mid \ell$ iff $\Theta_\vartheta y \in \mathrm{integralForms}(\iota)$ for every twist $\vartheta$ with $\gcd(\ell, \operatorname{normQ}(\vartheta)) = 1$. Computing the lower covolume bound (Theorem C) for this extrinsic lattice accounts for **228 modules / 149,511 lines (31.6% of the entire tree)** (Selmer groups, Ribet/Prasanna congruences, Breuil–Kisin frames, Galois representations, integral Shimura models).
2. **The tiny reusable engine (Reading K′):**
   The carrier-free core of November is just **12 files / 4,074 lines (0.9% of the tree)**, centered on the abstract theorem `TwistedLattice.covolume_add_index_nonneg`:
   - `h_inj : ∀ ξ : T, Function.Injective (L.lift ξ)`
   - `h_indep : LinearIndependent ℂ (Sum.elim y z)` with `finrank ℂ V = n + n'`
   - `hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι)`
   - `hc : L.CovolumeLe y c` (Gram determinant of all `Aut ℂ`-conjugates of `L.lift 1 (y i)`)
   - `hδ : L.IndexLe y δ` (**crucial constraint:** at each $\iota \mid \ell$ one carrying matrix over $\mathcal{O}_\iota$ carries $y$ into the integral vectors with loss $\delta_\ell$, and **the matrix does not depend on the twist**)
   - `hz_int`, `hz_short` for the complementary basis `z`, and `hγ : HeightLe b_denom (...)`
   - `hZ : HeightLe b_volume (fun ι => L.volume 1 / L.volume (θ ι))`, where `HeightLe c y` demands **one global nonzero multiplier `H : ℂ` independent of `ι`** (`‖σ H‖ ≤ exp α` for all `σ ∈ Aut ℂ`, `‖ι.iso (H * y ι)‖ ≤ l^(h l)`, `α + ∑ h l log l ≤ c`)
   - Conclusion: `0 ≤ c + 2 * δ + n' * (b_short + b_denom) + b_volume`.
   The negative term `-mainAmount` enters exclusively through a **negative** `b_volume` (`HeightLe` of `Z(1)/Z(θ ι)`).
3. **Why complete one-point jet filtrations fail & why `W7-04` at split $p = 5$ saw zero November gain:**
   - For any formal parameter $T = z + \cdots$, the complete jet matrix $(\partial_z^i T^j(0))_{0 \le i,j < N}$ is triangular with diagonal $i!$ and determinant $\prod_{i<N} i!$ independent of the formal group; prime sums can only arise from **jets of one prescribed high order** (or restricted graded pieces).
   - In November, `gain_p = 0` at **every split prime** (`gain_eq_zero`), because $\rho_p = v(\pi_p)/(q_p - 1)$ equals $1/(p-1)$ (split), $1/(p^2-1)$ (inert), and $1/(2p-2)$ (ramified), giving $\gamma_p = 1/(p-1) - \rho_p = 0$ (split), $p/(p^2-1)$ (inert), $1/(2p-2)$ (ramified).
   - On the CM curve $E: y^2 = x^3 - 2x$ (CM by $\mathbb{Z}[i]$, $K = \mathbb{Q}(i)$) with $Q = (-1, 1)$, Wave 7 (`W7-04`) computed $nQ = (a_n/d_n^2, b_n/d_n^3)$ for $1 \le n \le 12$, proved $\max |\mu_p(nQ)|_p = |d_n|_p$ for arbitrary admissible embeddings in `IsMarkedDisc 1`, and tested Frobenius lifts at split $p = 5 \equiv 1 \pmod 4$ (where November's $\gamma_5 = 0$!). Meanwhile $d_{12} = 2^2 \cdot 3^2 \cdot 7 \cdot 11 \cdot 13 \cdot 23 \cdot 47 \cdot 239 \cdot 359 \cdot 577 \cdot 1201$ has a **supersingular/inert Wieferich collision $3^2 \mid d_{12}$** ($p = 3 \equiv 3 \pmod 4$) and inert primes $7, 11, 23, 47, 239, 359 \equiv 3 \pmod 4$ where $\gamma_p = p/(p^2-1) > 0$!

---

## Pure-Mathematical & Computational Targets

### Target 1 — Inert/Supersingular Prime Divisibility & Single-Order Jet Test on $(E: y^2 = x^3 - 2x, Q = (-1,1))$
Work on the CM elliptic curve $E: y^2 = x^3 - 2x$ over $\mathbb{Q}$ (CM by $\mathbb{Z}[i]$) with $Q = (-1, 1)$ and additive formal-group coordinate $z$ (so $x = z^{-2} + \cdots$, $y = -z^{-3} + \cdots$, formal parameter $T = -x/y = z + \cdots \in \mathbb{Z}[\tfrac{1}{2}][[z]]$).
1. **Exact inert-prime expansion ($p = 3, 7, 11, 19$):** Compute the exact formal logarithm $\log_{\widehat{E}}(T)$ and exponential $T(z)$ up to sufficiently high degree (at least degree $p^2 + 5$ for $p = 3, 7, 11$ and degree $25$ for $p = 19$) in exact arithmetic, verify the exact Hurwitz/formal-group divisibility bound $v_p(\partial_z^j (T^r)(0)) \ge v_p(j!) - j \rho_p$ (with $\rho_p = 1/(p^2-1)$, $\gamma_p = p/(p^2-1)$), and compare against split primes $p = 5, 13$ (where $\gamma_p = 0$).
2. **Test the supersingular Wieferich collision $3^2 \mid d_{12}$ and inert collisions $7, 11, 23, 47 \mid d_{12}$:**
   Directly test the reformulated **Test 1.4**: fix a **single prescribed jet order $j$** (avoiding the triangular $\prod i!$ collapse of full filtrations) and evaluate jets $\partial_z^j f(0)$ for $f \in A_{\le k}$ (functions on $E$ with poles only at $O$, plus marked functions vanishing at $nQ$) at inert primes $p \in \{3, 7, 11\}$.
   - Determine explicitly whether single-order $p$-adic jet divisibility at inert primes $p \equiv 3 \pmod 4$ yields ANY stronger bound on $v_p(d_n)$ (for $n = 4, 8, 12$, where $v_3(d_4) = 1, v_3(d_{12}) = 2$, $v_7(d_4) = 1$, $v_{11}(d_{12}) = 1$) than `IsMarkedDisc 1`'s exact radius $|\mu_p(nQ)|_p = |d_n|_p$, OR prove a sharp obstruction explaining why single-order jets at $O$ do (or do not) detect the exponent $v_p(d_n) \ge 2$ at $nQ$!
3. **Compare November's curve vs $E: y^2 = x^3 - 2x$ under `IsDisc 1`:** Explicitly check whether `IsDisc 1` on $E: y^2 = x^3 - 2x$ at finite primes $p \ge 3$ also has maximal finite radius $|\mu_p|_p = 1$ (matching November's curve $y^2 + a_1 xy = x^3 + x$ at good places), and determine what happens at the bad prime $p = 2$ (additive reduction, $\Delta = 512 = 2^9$)!

### Target 2 — Reading K′ Stress Test: Intrinsic Realizability of `TwistedLattice.covolume_add_index_nonneg` with `b_volume < 0`
Directly test whether November's 12-file abstract `TwistedLattice` engine (`covolume_add_index_nonneg`) can produce a **non-trivial negative volume height `b_volume < 0`** on a **finite-dimensional intrinsic lattice** (where the integral structure on $V$ is given intrinsically, e.g., $V_{\mathbb{Z}} = \mathbb{Z}^d$, rather than extrinsically via $\bigcap_\vartheta \Theta_\vartheta^{-1}(\mathcal{L}_\vartheta)$):
1. Analyze the exact algebraic mechanism making `b_volume < 0` possible in `HeightLe b_volume (fun ι => Z(1) / Z(θ ι))`:
   - Recall that if $Z(1)$ and $Z(\xi)$ are positive algebraic numbers (Gram determinants of maps on a $\mathbb{Q}$-vector space), then for a **fixed** $\xi$ independent of $\iota$, the product formula forces $\log \max_\sigma |\sigma(H)| + \sum_\ell \log |H \cdot Z(1)/Z(\xi)|_\ell \ge 0$ (Wait: verify carefully using the exact definition of `HeightLe`!).
   - Show **precisely** how varying the twist $\theta(\iota)$ with the prime $\ell$ breaks the single-element product formula and achieves `b_volume < 0` (by choosing $\theta(\iota)$ so that $Z(1)/Z(\theta(\iota))$ has small $\ell$-adic norm at EVERY $\ell$, while `H` is global and independent of $\iota$!).
2. **Construct an explicit, minimal, concrete finite-dimensional intrinsic `TwistedLattice`** (e.g. $V = \mathbb{C}^2$ or $\mathbb{C}^d$ with explicit rational/algebraic lift matrices $\Theta_\xi$, explicit `IsAllowed l ξ`, explicit twist-independent carrying matrix `IndexLe`, explicit global multiplier `H`, and explicit prime-varying twists $\theta(\iota)$) that satisfies **ALL** hypotheses of `covolume_add_index_nonneg` with **`b_volume < 0` strictly** — AND identify the **exact minimal arithmetic cost** required of the lifts $\Theta_\xi$ to achieve `b_volume < 0` without destroying `IndexLe` (twist-independent carrying matrix) or `hz_int`!
3. **Prove the exact trade-off / obstruction theorem for intrinsic vs. extrinsic `TwistedLattice`:**
   If $V$ already has an **intrinsic** $\mathbb{Z}$-lattice $L_0 \subset V$ such that every allowed lift $\Theta_\xi$ maps $L_0$ into $\mathcal{L}_\xi$ integrally (`L_0 ⊆ integralVectors`), show precisely how `b_volume` relates to the covolume of $L_0$ and the primes dividing $\det(\Theta_1^* \Theta_1)$ vs $\det(\Theta_\xi^* \Theta_\xi)$:
   - Prove explicitly whether an intrinsic lattice **can** avoid Theorem C's 149K-line extrinsic-integrality proof whenever one has an intrinsic sublattice $L_0 \subseteq \bigcap_\xi \Theta_\xi^{-1}(\mathcal{L}_\xi)$ of computable covolume, **OR** prove where/why any such intrinsic lattice either reproduces the exact bound trivially (already implied by $\operatorname{covol}(L_0)$ without twists!) or genuinely gains a strict saving over untwisted Minkowski/Hadamard!
   *(Be brutally rigorous here: if an intrinsic lattice $L_0$ satisfies $\Theta_1(L_0) \subseteq \mathcal{L}_1$ directly, does untwisted Hadamard on $L_0$ ALREADY give a bound, or can prime-varying twists $\Theta_{\theta(\iota)}$ beat the untwisted covolume of $L_0$? Prove the exact theorem with a concrete numerical comparison!)*

---

## Mandatory Lean `4.34.1` Formalization Requirements (Gate-A v3)

Deliver **one complete, self-contained Lean `4.34.1` (`Mathlib v4.34.1`, commit `d13f23b7`) module** named `Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean` in a **single closed** ```` ```lean ```` code block inside your Markdown reply.

**Strict Gate-A v3 Compliance Rules:**
- **Imports:** `import Mathlib` and `import SharpMordellConjecture` (the unmodified archive file from the attached TAR).
- **Zero cheats:** NO `sorry`, NO `admit`, NO custom `axiom`, NO `unsafe`, NO `set_option maxHeartbeats 0` (use at most `set_option maxHeartbeats 1600000`), NO proxy structs duplicating `SharpMordellConjecture.IsDisc` / `SharpMordellConjecture.IsMarkedDisc` / `SharpMordellConjecture.IsPointedCurve`.
- **Mandatory concrete theorems to formalize and prove in Lean:**
  1. **Exact `TwistedLattice` & `HeightLe` core theorem:** Formalize the exact finite-dimensional `TwistedLattice` inequality (`covolume_add_index_nonneg` over a concrete prime/place model or finite-set product-formula model) AND prove:
     - **Positive concrete witness:** An explicit finite-dimensional matrix family $(V, \Theta_\xi, \theta, H)$ achieving `b_volume < 0` strictly (proving exact numerical inequalities, e.g. via prime-varying diagonal/block lifts!) while satisfying all hypotheses including twist-independence of the carrying matrix and global `H`.
     - **Negative control witness (same file):** Prove explicitly that if the twist $\theta$ is **constant** (independent of $\ell$) on a nonzero algebraic scalar $q \in \mathbb{Q}_{>0}$, then `HeightLe b (fun _ => q)` forces $b \ge 0$ (no negative volume height without prime-varying twists!), AND prove the intrinsic-sublattice comparison theorem from Target 2.3!
  2. **Exact inert vs. split formal-group gain & $E: y^2 = x^3 - 2x$ theorems:**
     - Exact rational values of $\rho_p$ and $\gamma_p = 1/(p-1) - \rho_p$: $\gamma_p = 0$ for split $p = 5, 13$, $\gamma_3 = 3/8$, $\gamma_7 = 7/48$, $\gamma_{11} = 11/120$, $\gamma_{19} = 19/360$, and the complete-jet triangular determinant identity $\det(\partial^i T^j(0))_{i,j<N} = \prod_{i<N} i!$.
     - Exact arithmetic & `SharpMordellConjecture.IsMarkedDisc 1` theorems for $E: y^2 = x^3 - 2x$, $Q = (-1,1)$, $12Q$ ($3^2 \mid d_{12}$ supersingular Wieferich collision, $7, 11 \mid d_{12}$), AND the bad-prime $p = 2$ `IsDisc 1` radius analysis on $E$ against unmodified `SharpMordellConjecture.IsDisc` / `IsMarkedDisc` (with both positive and negative witnesses!).
  3. End with `#print axioms` on every public theorem.

## Output Discipline
- Use explicit epistemic tags: `[proved]`, `[computed]`, `[obstruction]`, `[open]`.
- Do NOT claim you compiled Lean unless you actually ran Lean `4.34.1`; if no Lean binary exists in your sandbox, state that clearly and verify every calculation with exact Python arithmetic in your sandbox before emitting the complete inline ```` ```lean ```` file.
- Do NOT create `.zip`/`.tar` archives, do NOT run `elan`/`lake`/`curl`, and include ALL final mathematical proofs, tables, and the **complete** Lean file inline in your final response.
