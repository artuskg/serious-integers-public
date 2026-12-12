# Wave 21 Strategic Planning Consensus — Sol, Fable 5.2 & Carbon (`05dcca4`)

**Status:** Standing Wave-21 planning anchor (NOT a theorem claim; `Gate C: 0/6`).
**Operator Mandate (`2026-12-12T15:56Z`):** Hold Dual Full-Hindsight Discovery and the 24-lane Wave-21 `6 Pro` salvo until ALL remaining Wave-20 technology-transfer lanes (`Combined Construction`, `P2/P3 Closure`), the final `2/8` Wave-20 `6 Pro` audits (`W20-BIG3-SALVAGE`, `W20-BIG4-TURN2`), active discovery/architect seats (`Fable Architect #2`, `Fable Seat #1 R2`, `Carbon Run #6`, `Astra Lane 2 R9`, `Phase-2 Lab R7`), Wiki v24, and `.ee/` v2 + hindsight-bundle sync complete. Plan deeper rather than burning compute on misdirected runs.

---

## 1. Independent Tri-Family Diagnosis of Programs A, B, C & "Stable Arithmetic Capacities"

### A. Shared Critique of Naive Tensorization / "Stable Capacities" (`ROUND6 §1.3`)
Both **Fable 5.2** and **Carbon (`gemini-4-carbon`)** independently converged on the exact same structural boundary:
- $\lim_{k\to\infty} H_k^{1/k} = \max(1, t_8^3 t_{48})$ (`421e95b §1.3`) kills **only** the *fixed-frame* additive integral-rounding tax (`k(3A_8+A_48)/2`), reducing integral lift height to the real cube-duality / LP relaxation price $t_8^3 t_{48}(p)$ which *already* carries the full `abc`-type content (`§2.1` Eq. `(9)`).
- **Non-commuting limits are where the real arithmetic sits:** $k\to\infty$ (tensor stabilization) and $p, D \to \infty$ (moving arithmetic families) **do not commute**, witnessed explicitly by `BIG7` (`05dcca4`): $E_{m,3}/m \ge D/(232m+3)$ ($E_{16,3}^{\rm full}/16 \ge D_{F_3}/3715 - O(1)$, slope floor `2/7429`) and depth-2 `4/(15m+4)`. Total surplus remains $\gtrsim D/232$ at every fixed power $m$, while $m\to\infty$ sends $E_m/m \to 0$ without touching the scalar sign $h(u_n) - D_{F_n}$. Changing the image lattice also shifts $t$ by $|Q_d|$.
- **Naive operational axioms fail all standing decoys:** Tensorization, specialization, and dualization survive in characteristic $p \ne 2$ (`N1–N3` Frobenius cusps $\mathrm{Fr}\circ[m]$, $\delta = 2pm^2 - 2$), `U5`'s unimodular diagonal family $\operatorname{diag}(\varepsilon,\varepsilon^{-1})\mathbb Z^2$ defeats covolume + duality ($Q_d=0$, $\lambda_1=\varepsilon\to 0$), Rademacher passes `R_trace` almost surely ($A(X)=o(X)$ a.s., $A(\infty)=\infty$), and Habiro kills derivation-type transport.

### B. Carbon's 3-Axiom Origin-of-the-Sign Law & 5-Decoy Falsification Gate
$Q_d = (\operatorname{im}(d_{\mathbb Q})\cap N_{\mathbb Z})/\operatorname{im}(d)$ **alone** cannot supply the global sign (`U5` has $Q_d=0$, `M=4096` has Gorenstein-symmetric $Q_d$). Separating genuine global arithmetic objects requires **three joint axioms** on $d: M_{\mathbb Z} \to N_{\mathbb Z}$:
1. **Characteristic-0 cotangent scaling ($d_{\mathbb Q}$ injective, $p\cdot 1 \ne 0$):** $[m]^*$ scales cotangents by $m$ vs. height by $m^2$ $\implies$ rejects char-$p$ Frobenius cusps (`N1–N3`, $d\mathrm{Fr}=0$).
2. **Global $\mathbb Z$-multiplicative / all-twist reciprocity closure:** lifts to a $\mathbb Z((q))$-Laurent subring with Weil $+pX^2$ determinant (`ACTIVE_ERRATA.md` L35–L37) OR satisfies all-modulus $(u,v)$-additive-twist reciprocity $\implies$ rejects `M=4096` non-Laurent Gorenstein, Eisenstein/nodal $(1-X)(1\pm pX)$ rows, and a.s. sublinear Rademacher `R_trace` ($A(\infty)=\infty$).
3. **Field-norm / Hecke-coset gluing across $Q_d$:** dual-coset linking $(T^\vee/O^\vee)\times(O/T)\to \mathbb Q/\mathbb Z$ (`BIG7 §6`) coupling real axes via a global product formula $\prod_v|\cdot|_v \ge 1$ $\implies$ rejects decoupled $\operatorname{diag}(\varepsilon,\varepsilon^{-1})\mathbb Z^2$.

**Mandatory 5-Decoy Falsification Gate (applies to every Wave-21 Programm B / Counter-Architecture lane):**
Every proposed globalization or sign mechanism MUST explicitly reject all 5 standing decoys:
1. Characteristic-$p$ Frobenius cusps $\mathrm{Fr}\circ[m]$ (`N1–N3`, $\delta = 2pm^2 - 2$).
2. Unimodular diagonal lattices $\operatorname{diag}(\varepsilon,\varepsilon^{-1})\mathbb Z^2$ (`BIG7 U5`).
3. Almost-surely sublinear Rademacher `R_trace` with $A(\infty) = \infty$ (`BIG7 E4`).
4. `M=4096` split maximal Gorenstein non-Laurent packet (`W20-BIG4-T2`).
5. Eisenstein $a_n=\sigma_1(n)$ / nodal $(1-X)(1\pm pX)$ lifts (`ACTIVE_ERRATA.md` L35–L37).

### C. Two Concrete Non-Shtuka / Non-Habiro Constructions for Fable's Full-Hindsight Lane
1. **Strassen-type asymptotic spectrum of marked integral frames** under $(\otimes, \oplus)$, preordered by integral marked maps, tracking the pair **(sup-height, support)**: if the spectrum collapses to the single archimedean point $t$, capacity theory is dead; if support creates genuinely new spectral points, they bridge directly to Programm C's sparsity-vs-orbit inequality.
2. **Kolyvagin-style derivative system on leading brackets:** `ROUND6 §1.1`'s prime population $q-1=rD$ has Kolyvagin prime-population shape and the unit-average identity has norm-relation shape; formalize distribution relations between $A_{\ell q}$ and $A_q$ via a derivative operator in $\mathbb Z[\operatorname{Gal}(\mathbb Q(\zeta_r)/\mathbb Q)]$ targeting `ROUND6`'s `next_attack` (full rank preserving attained values).

### D. Sharp Program Targets & Promotion Gates
- **Programm A (Higher-Dim CM Lang–Silverman):** Start with simple **cyclic quartic CM abelian surfaces** — target-side reflex-norm span $C \le 14400\Delta^3 H^8$ is verified (`0b4bcde`); isolate source-side reflex discriminant $\Delta$ (abelian field $\implies$ check Colmez formula + complex odd characters for effective $h^-$ bounds without Siegel-zero obstruction) and polarizable **orbit size** $H$ (kill any bound controlling only class-group exponent!).
- **Programm B (Moving-Parameter Globalization & Origin of the Sign):** ZERO pure formalism! Must satisfy the **5-Decoy Gate** AND either deliver a moving-$p$ bound toward `5/16` (`ROUND6 §2.1`), an `A14`/`M10` complement-height bound compatible with $D_{F_3}/3715 - O(1)$, a non-trivial Strassen `(sup-height, support)` spectral point, or an explicit non-commuting $(m, D)$ theorem.
- **Programm C (Universal Exact Transport + `B<-C` Bridge):** Abstract exact reciprocity + Galois-orbit collapse beyond $A_5$ (and test Kolyvagin derivative systems on $q-1=rD$). **Carbon $\mathbb Z$-Multiplicity Gate:** reject any C-to-B bridge whose interpolation drops bounded $\mathbb Z$-multiplicities (`ROUND6 §5`) or omits `BIG7 §8`'s inverse-jet upper jaw.

---

## 2. Sol's Round-2 Synthesis & Finalized Wave-21 Strategic Paradigm (`2026-12-12T16:05Z`)

### A. Revised Working Hypothesis: *Uniform Integral Rigidity under Exact Arithmetic Transport*
- **Stable Arithmetic Capacities** (`ROUND6 §1.3`) is demoted to a potential special mechanism, NOT the primary unifying candidate.
- **New primary mandate (especially for Fable):** *Abstract the mathematics that already works* (Programm C's chain: **exact local transport identities $\to$ Galois-forced coherence $\to$ bounded integral complexity $\to$ contradiction with asymptotic growth**), rather than inventing an abstract world first. Programm C becomes the constructive launchpad for Programm B.

### B. Two Sharp Counter-Checks to Enforce on Fable & Carbon
1. **Exact Non-Commuting Limit Distinction (checking Fable/Carbon):** `BIG7`'s $E_{m,3}/m \ge D_{F_3}/(232m+3) - O_m(1)$ rules out a uniformly bounded *absolute* fee at fixed $m$, **not** automatically uniform vanishing of the *discriminant-normalized* error $E_{m,3}/(m D_{F_3})$ as $m\to\infty$. Keep absolute vs. discriminant-normalized convergence cleanly separated.
2. **Non-Axiomatic Metric Coupling (checking Carbon Axiom 3):** The scalar product formula $\prod_v|\cdot|_v \ge 1$ is compatible with anisotropic archimedean lattices (`diag(ε, ε⁻¹) ℤ²` has $\det = 1$) and does **not** by itself refute `U5`. Carbon must derive the extra coupling of metric directions from an actual arithmetic construction rather than smuggling positivity into an axiom.

### C. Two Concrete High-Priority Technical Probes
1. **Kolyvagin Derivative Operator on Actual Analytic Coefficient Families (Fable + C→B):** Using $D = \sum_{j=1}^{n-1} j\sigma^j$ and $(\sigma-1)D = n - \sum_{j=0}^{n-1}\sigma^j$ on cyclic operators of order $n$: test whether compatible norm and restriction relations can be constructed on the actual analytic coefficient families (beyond merely matching the $q-1=rD$ prime population shape!).
2. **Elementary Source-Side Attack on Cyclic Quartic CM Surfaces (Programm A — Astra lane, verify before relying!):**
   - For cyclic quartic CM $K/\mathbb Q$ with generator $\sigma$, complex conjugation $j=\sigma^2$, quartic Dirichlet character $\chi$ of conductor $f$:
     - Relative class number: $h^-(K) = \frac{Q_K w_K}{4\pi^2} f |L(1,\chi)|^2$ (odd characters $\chi,\bar\chi$ are complex conjugate).
     - Elementary de la Vallée Poussin quartic positivity ($3 + 4\cos\theta + \cos 2\theta = 2(1+\cos\theta)^2 \ge 0$): $\zeta(s)^3 |L(s,\chi)|^4 |L(s,\chi^2)| \ge 1$ for real $s > 1$ — note $|L(s,\chi^2)|$ sits in the **numerator**, so only an *upper* bound on the real quadratic $L$-function is needed (zero Siegel-zero obstruction!) $\implies$ effective lower bound $|L(1,\chi)| \gg (1+\log f)^{-7}$ (verify exact constants!).
     - Reflex-norm image: $(1-\sigma)(1+\sigma) = 1-j \implies |\operatorname{im}R| \ge |\operatorname{im}(1-j)| \ge h^-(K)/2^{t-1}$ via Chevalley's ambiguous class number formula (`t` = ramified places in $K/K^+$, verify exact $h^-(K)$ vs $h(K)$ normalization!).
     - **Remaining concrete gap:** pass from $|\operatorname{im}R|$ on the ordinary class group to the actual **polarizable Galois orbit** (cf. Tsimerman's CM Galois orbit lower bounds) and include non-maximal order costs, then pair with our Carbon-verified target-side span $C \le 14400\Delta^3 H^8$ (`0b4bcde`).

---

## 3. Finalized 24-Lane Wave-21 `6 Pro` Allocation (Subject Only to Remaining Tech-Transfer & Wave-20 Audit Surprises)

| Track | Lanes | Exact Mandate & Gate |
|---|---:|---|
| **A — Global CM Extensions** | **`5`** | Simple cyclic quartic CM surfaces (elementary de la Vallée Poussin + Chevalley + Tsimerman polarizable orbits + `14400Δ³H⁸`) & higher-dim CM / non-CM printed-budget LS |
| **B — Fundamental Mechanism** | **`5`** | *Uniform Integral Rigidity under Exact Arithmetic Transport*; absolute vs. discriminant-normalized non-commuting limits; non-axiomatic metric coupling; Strassen `(sup-height, support)` spectrum; strictly 5-Decoy + Moving-Parameter gated |
| **C — Universal Exact Transport** | **`8`** | Abstract exact reciprocity + Galois-orbit descent beyond $A_5$; Kolyvagin derivative operator $(\sigma-1)D = n - \sum\sigma^j$ on actual analytic coefficient families; push single-population descent toward `4/5` |
| **Counter-Architectures / Plurality** | **`4`** | Explicitly test multi-mechanism hypotheses across the 41 files; strictly governed by 5-Decoy + Landmark + Plurality Kill Test |
| **Explicit `C → B` Bridges** | **`2`** | Transport a working exact-transport rigidity mechanism from Pillar 3 to Pillar 1/2 (guarded by bounded $\mathbb Z$-multiplicities + `BIG7 §8` inverse-jet upper jaw) |
| **Total** | **`24`** | **Hold until remaining Wave-20 tech-transfer, `BIG3`/`BIG4` audits, Wiki v24, `.ee/` v2 sync, and Dual Full-Hindsight pass complete** |

**Counter-Architecture First-Checkpoint Kill Test (Fable + Carbon combined):**
1. **5-Decoy Rejection:** Provably reject all 5 decoys above (terminate immediately if any decoy passes).
2. **Independent Landmark:** Re-derive at least one verified landmark (e.g., sharp `1/31` or an escape threshold) without cyclotomic orbit descent (terminate if output is already implied by the `13/15` barrier or `1/16` wall).
3. **Plurality Proof:** To establish multiple distinct mechanisms behind the 41 files, exhibit a decoy satisfying Mechanism 1's hypotheses where Mechanism 2's archive analogue fails, and the converse.

---

## 4. Dual Independent Full-Hindsight Launch Architecture (Post Tech-Transfer + `.ee/` v2 Sync)

1. **Hindsight Lane A — Fable 5.2 (Full-Hindsight Hunches/Bridges Bias, blind to Carbon Lane B until sealed):** Construct $\ge 2$ distinct globalization mechanisms (at least one outside Shtukas/Habiro/Frobenius; explicitly testing Strassen `(sup-height, support)` spectrum and Kolyvagin derivative systems on $q-1=rD$), gated by the 5-Decoy test.
2. **Hindsight Lane B — Carbon on the Dedicated Carbon Seat (Full-Hindsight Archaeology + Origin of the Sign & Duality Mandate, blind to Fable Lane A until sealed):** Full 20-wave Fable/Astra/Carbon rollouts + all sealed `6 Pro` transcripts + read-only `ee` index, testing the 3-Axiom Sign Law, $Q_d$ dualities across all three walls, Universal Exact Transport, and sharp impossibility/missing-axiom theorems.
3. **Pre-Dispatch Cross-Family Prompt Gate:** Both prompts pass bounded linear cross-family sharpening before launch; after BOTH seal, **Astra** synthesizes/tests Fable's mechanism(s) against Carbon's necessary duality/sign axioms and feeds directly into **Blueprint v2 + Carbon Architect #3 sign-off + the 24-lane Wave-21 `6 Pro` salvo**.
