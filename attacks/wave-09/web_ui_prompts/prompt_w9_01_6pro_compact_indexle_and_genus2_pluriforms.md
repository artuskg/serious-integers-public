# Wave 9 (`W9-01`) — `grh-compact` Twist-Dependent `IndexLe` (`one_determinant`) vs. Twist-Independent `TwistedLattice` & Multiplicity-Cost Scaling on Genus-2 Pluriforms (`SharpMordellConjecture.lean`)

You have the attached December 8, 2026 Lean archive (`statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Background & Exact Wave 8 Discoveries Driving This Test

Two Wave 8 results sharply reshaped Reading K′ (whether December's framework runs a carrier-free size-vs-divisibility determinant engine on an intrinsic lattice without November's 149K-line extrinsic Theorem C scaffold):

1. **`W8-01` Intrinsic Comparison Theorem & Sublattice Obstruction:**
   On November's readable `TwistedLattice` (`grh/` at `72fead10`):
   - `HeightLe(b, ι ↦ q) ↔ b + log q ≥ 0` for any constant $q \in \mathbb{Q}_{>0}$ (and `b ≥ -∑ s_ℓ log ℓ` for prime-varying rational ratios).
   - For any full-rank intrinsic lattice $L_0 \subseteq \Lambda_{\mathrm{int}}$ with basis $B$ and $g_\xi = \det\operatorname{Gram}(\Theta_\xi B)$, pairing integrality forces $b_{\mathrm{volume}} \ge -\log g_1$, so untwisted Fischer–Hadamard on $L_0$ ALWAYS dominates prime-varying twists for vectors already in $L_0$; conversely, exhibiting a sublattice $L_0 \subseteq \Lambda_{\mathrm{int}}$ alone gives the **wrong** inequality direction ($\operatorname{covol}(\Lambda_{\mathrm{int}}) = \operatorname{covol}(L_0)/[\Lambda_{\mathrm{int}}:L_0] \le \operatorname{covol}(L_0)$) for Theorem C's lower bound!
2. **Wave 8 Surgical Discovery in `grh-compact/` (`72fead10`):**
   `grh-compact/` is a **second, 4× shorter proof** (`794` modules, `76,149` code lines vs. `803` / `299,902` in `grh/`) that proves the exact same `Statements.lean`, with two crucial structural simplifications:
   - **No `TwistedLattice` / `targetLattice`:** Replaced by a `2`-file, `226`-line lattice layer centered on `one_determinant` (`grh-compact/src/New/Heights/OneDeterminant.lean`).
   - **Strictly weaker `IndexLe` (twist-dependent carrying matrix!):** Unlike readable `grh/`, `grh-compact`'s `Data.IndexLe` (`grh-compact/src/New/Endgame/ShortAndEnough.lean#L128-L132`) allows the carrying matrix at $(\iota, \vartheta)$ to **depend on the twist $\vartheta$**, requiring only a **twist-independent loss bound $\delta_\ell$** — and Theorem C STILL holds!
   - **Exact Multiplicity-Cost Scaling Law (`m ≤ 2√x`):** Both `grh/` and `grh-compact/` hit two simultaneous bottlenecks inside Theorem C (`C · m² ≤ x · log² b`, where `m` is the chain length / multiplicity): finite places (`FitTwistsExist`: `m` low Hodge–Tate jumps) and infinite places (`LiftVolumeHeight`: auxiliary space rank `12m + 1 - j`). Reaching the exponent `1/2` (`saving ~ 1/m ~ x^(-1/2)`) depends specifically on **cost per lift growing linearly in the multiplicity $m$** (whereas quadratic cost in $m$ would stop at exponent $2/3$, as noted in Alpöge's own upstream note item (14)!).

---

## Pure-Mathematical & Computational Targets

### Target 1 — Exact Separation Between Twist-Dependent `IndexLe` (`grh-compact`) and Twist-Independent `IndexLe` (`grh/`)
Work in a concrete finite-dimensional complex inner-product space $V$ with prime-allowed linear lifts $\Theta_\xi : V \to W_\xi$ and integral target lattices $\mathcal{L}_\xi(\iota)$:
1. **Prove strict separation of carrying-index costs:** Construct an explicit minimal finite-dimensional family $(V, \{\Theta_\xi\}, \{y_i\})$ (e.g., $V = \mathbb{C}^2$ with explicit rational lift matrices and an explicit twist family) where:
   - Under `grh-compact`'s **twist-dependent** `IndexLe`, a twist-dependent matrix $A_\xi(\iota) \in M_n(\mathcal{O}_\iota)$ carries $\{y_i\}$ into $\Theta_\xi^{-1}(\mathcal{L}_\xi(\iota))$ with strictly smaller uniform loss $\delta_{\mathrm{dep}}$ (e.g. $\delta_{\mathrm{dep}} = \log p$ or $0$),
   - Whereas under readable `grh/`'s **twist-independent** `IndexLe` (requiring ONE matrix $A(\iota)$ valid simultaneously for ALL allowed twists $\xi$), the minimal possible loss is strictly larger ($\delta_{\mathrm{indep}} > \delta_{\mathrm{dep}}$, or even grows arbitrarily large as the number of twists increases!).
2. **Prove the exact `one_determinant` inequality under twist-dependent `IndexLe`:** Verify cleanly why Theorem C's product-formula determinant lower bound `0 ≤ c + 2 * δ + n' * (b_short + b_denom) + b_volume` **STILL holds** when $A_\xi(\iota)$ is allowed to depend on the twist $\xi$ (because at each prime $\iota \mid \ell$ the product formula evaluates ONLY the single selected twist $\xi = \theta(\iota)$, so only $A_{\theta(\iota)}(\iota)$ enters the $\ell$-adic valuation of the Gram determinant!!).
3. **Check whether twist-dependent `IndexLe` escapes `W8-01`'s Intrinsic Comparison Theorem:** Prove explicitly whether allowing twist-dependent carrying matrices changes `b_volume ≥ -log g_1` for an intrinsic sublattice $L_0 \subseteq \Lambda_{\mathrm{int}}$, OR whether `b_volume ≥ -log g_1` remains invariant while ONLY the carrying loss `2δ` drops!

### Target 2 — Multiplicity-Cost Scaling of `SharpMordellConjecture.lean` Pluriforms (`IsPluriform`, `HasUnitMass`, `FormsLe`) on an Explicit Genus-2 Curve
Inspect `SharpMordellConjecture.lean` lines 80–130 (`IsPluriform`, `IsIntegralForm`, `HasUnitMass`, `FormsLe`) in the attached TAR carefully!
Work concretely on the smooth genus-2 hyperelliptic curve
$$C : y^2 = x^5 - x \qquad (\text{or } y^2 = x^6 + 1,\ \text{pick whichever gives the sharpest exact algebra!})$$
over $\mathbb{Q}$ with base point $P = \infty$ (or a rational Weierstrass/non-Weierstrass point $P$, verifying `IsPointedCurve 2 A` explicitly!):
1. **Exact basis and dimension scaling with tensor power (multiplicity) $m \ge 1$:**
   - By Riemann–Roch on a genus-$g$ curve ($g = 2$), $\dim H^0(C, \omega_C^{\otimes m}) = g = 2$ for $m = 1$ and $(2m - 1)(g - 1) = 2m - 1$ for $m \ge 2$ (`1, 3, 5, 7, ...`).
   - Compute the explicit bases of $H^0(C, \omega_C^{\otimes m})$ for $m = 1, 2, 3, 4$, verify how `IsPluriform`, `IsIntegralForm`, and `HasUnitMass` behave on them at finite places $v$ (via the logarithmic derivative $u'/u$ test in `IsIntegralForm`!) and at $\infty$ (via the $L^{2/m}$ mass integral!).
2. **Test the exact cost-per-unit-of-multiplicity scaling of `FormsLe` vs. November's linear-$m$ vs. quadratic-$m$ law:**
   - As the pluriform power $m$ grows, compute how: (a) the number of sections $d_m = (2m-1)(g-1) \asymp 2(g-1)m$, (b) the logarithmic derivative / integral-form denominator cost, (c) the archimedean mass normalization (`HasUnitMass`), and (d) the Bost–Arakelov determinant degree $\widehat{\deg}\det H^0(\mathcal{X}, \omega^{\otimes m}) = \frac{m(m-1)}{2}\omega_{\mathrm{Ar}}^2 + \cdots$ scale with $m$!
   - **CRITICAL CHECK:** Notice Mumford's formula $\widehat{\deg}\det H^0(\mathcal{X}, \omega^{\otimes m}) \sim \frac{1}{2} m^2 \omega_{\mathrm{Ar}}^2$ grows **QUADRATICALLY** in $m$ while $\operatorname{rank} H^0(\omega^{\otimes m}) \sim (2g-2)m$ grows **LINEARLY** in $m$, so the **average slope per section** $\mu(\det H^0(\omega^{\otimes m})) = \frac{\widehat{\deg}\det}{\operatorname{rank}} \sim \frac{m}{4(g-1)} \omega_{\mathrm{Ar}}^2$ grows **LINEARLY** in $m$!
   - Compare this exact Arakelov slope scaling directly against `SharpMordellConjecture.FormsLe` (`∑_v log ‖η_v(P)‖` divided by $m$!) and determine whether `FormsLe` achieves **linear** scaling in $m$ (matching November's `m · rem` vs linear-in-$m$ cost per section!) or hits a concrete distortion/error bottleneck at $m \ge 2$!

---

## Mandatory Lean `4.34.1` Formalization Requirements (Gate-A v3)

Deliver **one complete, self-contained Lean `4.34.1` (`Mathlib v4.34.1`, commit `d13f23b7`) module** named `Wave9_CompactIndexLe_And_Genus2Pluriforms.lean` in a **single closed** ```` ```lean ```` code block inside your Markdown reply.

**Strict Gate-A v3 Compliance Rules:**
- **Imports:** `import Mathlib` and `import SharpMordellConjecture` (the unmodified archive file from the attached TAR).
- **Zero cheats:** NO `sorry`, NO `admit`, NO custom `axiom`, NO `unsafe`, NO `set_option maxHeartbeats 0` (use at most `set_option maxHeartbeats 1600000`), NO references to `*.statement`.
- **Mandatory concrete theorems to formalize and prove in Lean:**
  1. **Exact `one_determinant` inequality under twist-dependent carrying matrices** AND the **strict separation witness** (with BOTH positive and negative controls in the same file!) proving that twist-dependent `IndexLe` strictly lowers the minimal carrying loss $\delta_{\mathrm{dep}} < \delta_{\mathrm{indep}}$ on an explicit concrete finite-dimensional matrix family while preserving `0 ≤ c + 2 * δ + b_volume` AND preserving `W8-01`'s intrinsic lower bound `b_volume ≥ -log g_1`!
  2. **Exact genus-$g$ Riemann–Roch & Mumford quadratic-degree / linear-slope scaling theorems** (`(2m - 1)(g - 1)` rank, $\frac{m(m-1)}{2}$ leading coefficient, exact $m$-scaling of `SharpMordellConjecture.MilnorWood.IsPluriform` / `FormsLe` interfaces against unmodified `SharpMordellConjecture.lean` — with both positive and negative concrete controls!).
  3. End with `#print axioms` on every public theorem.

## Output Discipline
- Use explicit epistemic tags (`[proved]`, `[computed]`, `[obstruction]`, `[open]`).
- Do NOT run `lake`, `elan`, or `curl`, and do NOT create `.zip`/`.tar` archives. If a Lean `4.34.1` binary is present, you may invoke `lean` directly (never `lake`); otherwise state honestly that it is uncompiled and verify all matrix/algebra/numerical calculations with exact Python arithmetic before emitting the complete inline ```` ```lean ```` file.
