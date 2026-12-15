# Wave 23 · Wall 1 · Blind Alignment Audit of `W1.crossingPrice` vs `CP-W1-181..200` (Contract v1.0)

**Coordinator Archival Wrapper (`private-archive` v1.0 §4):**
- **Frozen blind worker:** `gemini-4-carbon` (zero-shell, read-only 12-file snapshot: anonymized `TARGET_CROSSING_PRICE.md` excerpt of `b0ebb4cb` + admitted `CP-W1-{152,153,154,155,181,187,189,193,198,199,200}.md`, zero prior commentary or verdicts).
- **Coordinator witness execution (`python3 -B`, `12:58Z`):**
  - **Test 1 ($3\times 4$ weighted-log-rank counterexample):** Verified exact integers `2^5 * 3^7 = 69984 < 78125 = 5^7`, `972 * 2187 = 2125764 > 2097152 = 2^21`, and `5 ln 3 + 2 ln 2 = 6.879355804460 > 6.797230597308 = 7 ln(1 + 2^{5/7})`.
  - **Test 2 (non-convex 4-point interior witness in $\Omega$):** Verified `a=(-1,0), b=(2l,2t), c=(2l+G,0), d=M=(2l,t)` at `l=1/100, G=2, t=1` has zero intersecting diagonal pairs and `0.5*(ab+bc+cd+da) = 4.36900216 > 4.04675532 = 0.5*Perim(abc)`. **Arithmetic typo caught in blind report's inline barycentric formula:** the frozen text prints `d = (1/2)b + (l/(1+2l+G))a + ((1+l)/(1+2l+G))c` (which sums to `253/302 != 1`); the exact strictly positive barycentric coordinates are `u = G/(2(1+2l+G)) = 50/151`, `v = 1/2`, `w = (1+2l)/(2(1+2l+G)) = 51/302` (sum `= 1`, matching `d = (2l, t)` identically). The geometric witness and conclusion stand unchanged.
- **Coordinator `RESEARCH_GOVERNANCE.md` §5.1 check:** Trigger #6 (external OAI Lean modules & unstaged upstream CPs) applies to any attempt to promote `OBS-W1-TENSOR` to `discharged` — `OBS-W1-TENSOR` stays `open` (`Gate C/D +0/6, +0/41`) pending operator `MANIFEST.json` decision and Lean verification of the 3 isolated pins (`Flat.width` Cauchy perimeter, `ColdPrice` `IsBlock` lower bound + product additivity, `Layout.Res` trivial scalar valuation & coincident-leg grouping).

---

## Five Mandatory Epistemic Buckets (v2)

### 1. `LOAD-BEARING PROVED` (`ALIGNMENT-AUDIT | INDEPENDENT-2FAM`)
- **Quantifier, Field, Norm, Weight, and Super-Polylog Compatibility (`W1.crossingPrice`/`W1.Selected` vs `CP-W1-155..200`) `[implication | independent_audit | class]` (`exec: false`):** Blind 2nd-family check across all 11 staged Wall-1 CPs found zero contradictions on number-field embedding `W1.allFields` / `W1.pull`, place weights $n_v = \deg(v)/[K:\mathbb Q]$, adic power $1/(ef)$ and Euclidean/max local norms $F_v$, `∃ᶠ m in atTop` + placewise $Z_v$ in `W1.Selected`, super-polylog $\Psi(d)$ / $T \ge H^u$ amplification, and the `CP-W1-200` rectangular width-splitting repair of `CP-W1-193:128`.
- **$3\times 4$ Weighted-Log-Rank Refutation (`SURVIVED_HOSTILE_AUDIT`, 2-family verified + Python-executed) `[refutation | independent_audit | class]` (`exec: true`):** For **arbitrary real** cut weights $\alpha_C \in \mathbb R$ (no nonnegativity needed), $5\ln 3 + 2\ln 2 > 7\ln(1+2^{5/7})$ rules out any weighted-log-rank surrogate for the planar crossing price.
- **Paper Reduction Core (`F ⇒ M`, `M ⇒ Selected`, `Selected ⇒ ArchOnly`) `[implication | independent_audit | class]` (`exec: false`):** Weak-approximation and binomial high-tail constants verify cleanly on paper, and `ArchOnly` has no $m=0$ edge bug.

### 2. `CONDITIONAL / PARTIAL / NUMERIC` (`CONDITIONAL | SKETCH | NUMERIC`)
- **Literal Closure of `W1.crossingPrice` onto `CP-W1-152..200` (`GAP_OR_UNVERIFIED_INPUT`, `OBS-W1-TENSOR` stays OPEN):** Closing the alignment literally requires checking three concrete unstaged Lean pins in `b0ebb4cb` (plus unstaged `CLM-CP-W1-147..150`):
  1. `Flat.width` general convex-hull half-perimeter rule (Cauchy formula) on $|S| \ge 5$ and non-convex 4-point sets inside $\Omega$ (`W1.quad` alone covers only 4-point intersecting-diagonal sets, verified by the interior-point witness `M=(2l,t)`).
  2. `ColdPrice` exact `IsBlock` direct-sum **lower bound**, product additivity, scalar invariance, and finiteness off zero (`Price/Defs:22-76`).
  3. `Layout.Res` trivial scalar valuation (`|x|_triv <= 1`, permitting unbounded $K$-linear maps) and zero-cost coincident-site leg grouping (`Tensor/Layout:167-181`).
- **Standalone Gate-D `ColdPrice + ArchOnly` (`GAP_OR_UNVERIFIED_INPUT`):** `ArchOnly ⇒ F` depends on 29 unstaged OAI modules (`Price.Height.archOnly_height`), and a fixed 4-site localization cannot discharge the moving-site / multi-site CP Global Hypothesis.

### 3. `HUNCHES & UNEXPLORED BRIDGES` (`HUNCH | HALF-PROOF`)
- `none`

### 4. `FAILED / REFUTED / NEGATIVE REGISTER` (`REFUTED | BARRIER`)
- **Weighted-Log-Rank Functional on $3\times 4$ Rectangle (`REFUTED`, 2-family + executed):** Even arbitrary signed real cut weights fail $5\ln 3 + 2\ln 2 > 7\ln(1+2^{5/7})$.
- **Literal Discharge from `W1.quad` Alone (`BARRIER`):** `W1.quad` is inapplicable under all permutations to the interior-point 4-tuple $\{(-1,0),(2\ell,2t),(2\ell+G,0),(2\ell,t)\}$ inside $\Omega$.
- **Fixed 4-Site Localization for Gate D (`BARRIER`):** Cannot serve `CP-W1-152..198`'s moving-site and auxiliary-triangle layouts without all-finite-planar `ColdPrice` + Cauchy perimeter width.

### 5. `DO-NOT-REDO & KILL CRITERIA`
- Do not claim `W1.crossingPrice` literally discharges `OBS-W1-TENSOR` until the 3 unstaged Lean pins (`Flat.width` Cauchy perimeter, `ColdPrice` `IsBlock` lower bound/additivity, `Layout.Res` trivial valuation/coincident grouping) are Lean-verified and the operator resolves `MANIFEST.json` (Gate C) or a full all-layout standalone `ColdPrice + ArchOnly` proof is built (Gate D).
- Do not waste effort searching for weighted-log-rank surrogates (even with signed weights).

---

## Frozen Verbatim Blind Referee Report (4 Sections, Unedited)

## 1. Scoped Verdicts

- **(A) `W1.crossingPrice` / `W1.Selected` (as transcribed) discharging the global tensor-price hypothesis of `CP-W1-155/181/187/189/193/198/200` (and underlying `152/153/154`):** **`GAP_OR_UNVERIFIED_INPUT`**
  - *Summary:* No false mathematical claim or quantifier/norm/weight contradiction was found between the transcribed Lean predicates and the CP Global Hypothesis (`admitted/CP-W1-155.md:8-18`), and the rectangular width-splitting repair in `admitted/CP-W1-200.md:10-18` holds on paper. However, literal discharge fails to close from the staged text alone due to: (i) a genuine transcribed-interface gap between the 4-point intersecting-diagonal width theorem `W1.quad` (`TARGET_CROSSING_PRICE.md:35`) and the general convex-hull half-perimeter rule consumed on $\ge 5$-site and interior-point configurations inside the auxiliary triangle $\Omega$ (`TARGET_CROSSING_PRICE.md:191`; `admitted/CP-W1-154.md:54-59,78,92,115`), (ii) omission of core `ColdPrice` structure axioms—specifically the **lower-bound** direction of exact `IsBlock` direct-sum equality (`admitted/CP-W1-152.md:66`) and product additivity—from the §1 transcribed theorem (`TARGET_CROSSING_PRICE.md:33-35`), deferring them to unchecked §2 prose (`TARGET_CROSSING_PRICE.md:189`), and (iii) load-bearing `UNVERIFIED_EXTERNAL_INPUT` dependencies on unstaged Lean definitions (`Layout.Res` allowing arbitrary unbounded $K$-linear entries via the trivial scalar valuation, coincident-point leg grouping in `Layout`, and `ColdPrice`/`Flat.width` specifications) and unstaged intermediate CP lemmas (`CLM-CP-W1-147..150`).

- **(B) The $3\times 4$ weighted-log-rank refutation & standalone Gate-D `ColdPrice + ArchOnly` reduction:** **`GAP_OR_UNVERIFIED_INPUT`**
  - *Sub-verdict (B1) — $3\times 4$ rectangle weighted-log-rank refutation (`TARGET_CROSSING_PRICE.md:213`):* **`SURVIVED_HOSTILE_AUDIT`**. Self-contained and algebraically airtight across arbitrary site-dependent real cut weights $\alpha_C \in \mathbb R$ (even without assuming $\alpha_C \ge 0$).
  - *Sub-verdict (B2) — Standalone Gate-D `ColdPrice + ArchOnly` reduction & paper mechanism extraction (`TARGET_CROSSING_PRICE.md:3,26-29,132-198`):* **`GAP_OR_UNVERIFIED_INPUT`**. While `Selected ⇒ ArchOnly`, `M ⇒ Selected`, and the `F ⇒ M` weak-approximation / binomial-threshold reduction (`TARGET_CROSSING_PRICE.md:28,30,179-185`) verify cleanly on paper, `ArchOnly ⇒ F` (`TARGET_CROSSING_PRICE.md:28,177`) relies on 29 unstaged OAI Lean modules (`Price.Height.archOnly_height` in `Price/Height/Obstruction`), the §2 construction (`TARGET_CROSSING_PRICE.md:134-176`) is a high-level sketch over ~40 unstaged OAI modules, and a fixed four-site `ColdPrice + ArchOnly` localization (`TARGET_CROSSING_PRICE.md:195,197`) is insufficient for the multi-site/moving-site CP Global Hypothesis unless `ColdPrice` is constructed across all finite planar layouts with general Cauchy convex-hull half-perimeter width.

---

## 2. Interface Mismatches, Gaps, Hidden-Weakening Checks, and `UNVERIFIED_EXTERNAL_INPUT` Citations

1. **[Transcribed Interface Gap + `UNVERIFIED_EXTERNAL_INPUT`] 4-point intersecting-diagonal width (`W1.quad`) vs general convex-hull half-perimeter on $\ge 5$-site / non-convex planar sets:**
   - *Consumed by CP:* `admitted/CP-W1-152.md:10,21`, `admitted/CP-W1-153.md:10`, `admitted/CP-W1-154.md:10,19,54-59,115-121`, `admitted/CP-W1-155.md:10,65,94-101`, `admitted/CP-W1-181.md:10`, `admitted/CP-W1-187.md:10,72,123-136`, `admitted/CP-W1-189.md:10`, `admitted/CP-W1-193.md:10,84,135-148`, and `admitted/CP-W1-198.md:10` require $w = \frac{1}{2}\mathrm{Perim}(\operatorname{conv} S)$ (counting a segment twice) on **every** finite site set $S \subset \mathbb R^2$. In particular, the residue-lift price $L_\Omega$ (`admitted/CP-W1-154.md:54-59,78,92,115`, `admitted/CP-W1-187.md:123-136`, `admitted/CP-W1-193.md:135-148`) folds sums of $2m$ terms on site supersets inside the triangle $\Omega$ that simultaneously include triangle vertices $A, T_0, (2\ell, 2t)$ (or $J_0$), interior/side sites $L, M, (0,0), (2\ell,0)$, and arbitrary finite site sets of the auxiliary tensor $J$ inside $\Omega$, requiring $\mathrm{Flat.width}(S) \le W$.
   - *Provided in §1 transcription:* `W1.quad` (`TARGET_CROSSING_PRICE.md:35`) only proves $2\,\mathrm{Flat.width}\{a,b,c,d\} = d(a,b)+d(b,c)+d(c,d)+d(d,a)$ when segments $ac$ and $bd$ meet. While this covers the active convex trapezoid $\{A, L, M, T_0\}$ (since $A=(-1,0), M=(2\ell,t)$ and $L=(\ell,t), T_0=(2\ell+G,0)$ have intersecting diagonals on $[\ell,2\ell]$) as well as 2-point segments and 3-point triangles by vertex degeneracy ($d=c$), it **cannot** cover $|S| \ge 5$ or non-convex 4-point sets where one site lies strictly inside the triangle of the other three (where no pair of opposite segments meets), nor does `TARGET_CROSSING_PRICE.md:33-35` transcribe subset monotonicity or convex-hull invariance of `Flat.width`.
   - `TARGET_CROSSING_PRICE.md:191` explicitly concedes that identifying `Flat.width` with half the convex-hull perimeter via $\sqrt{2\pi}\,\mathbb E h_S(G) = \frac{1}{2}\int_0^{2\pi} h_S(u_\phi)\,d\phi$ and Cauchy's perimeter formula is an un-replayed paper step, and the definition of `Flat.width` in `Tensor/Flat/Defs` is unstaged (`UNVERIFIED_EXTERNAL_INPUT`).

2. **[§1 Transcription Omission + `UNVERIFIED_EXTERNAL_INPUT`] Exact `IsBlock` direct-sum lower bound, product additivity, scalar invariance, and finiteness off zero:**
   - *Consumed by CP:* `admitted/CP-W1-152.md:62-66` (consumed by `admitted/CP-W1-154.md:45`, `admitted/CP-W1-155.md:90`, `admitted/CP-W1-187.md:119`, `admitted/CP-W1-193.md:131`, `admitted/CP-W1-200.md:15`) requires the **exact direct-sum equality (lower-bound direction)** $\mathcal H(\bigoplus_{j=1}^m T_j) = (m-1)H_0 + H(C_{\mathrm{id}}) + w\log m$ after copying tag $j$ to $L$ so all four sites $\{A,L,M,T_0\}$ carry disjoint block tags. Soft block folding (`TARGET_CROSSING_PRICE.md:33`) supplies only the upper bound $\mathcal H(\sum_j T_j) \le w\log\sum_j e^{\mathcal H(T_j)/w}$ and cannot lower-bound $H(Y_0)$. Similarly, exact product additivity (used to cancel auxiliary wires in `admitted/CP-W1-152.md:54,60` and `admitted/CP-W1-154.md:54,112`), nonzero scalar invariance, and $H(0)=-\infty$ with $H(T)\in\mathbb R$ for $T\ne 0$ are omitted from `TARGET_CROSSING_PRICE.md:19-35` and appear only in the unchecked §2 description of `ColdPrice` (`TARGET_CROSSING_PRICE.md:189`, citing unstaged `Price/Defs:22-76`) — `UNVERIFIED_EXTERNAL_INPUT`.

3. **[`UNVERIFIED_EXTERNAL_INPUT`] `Layout.Res` entry constraint ("trivial absolute value $\le 1$") vs unbounded/non-integral $K$-linear restrictions in CP:**
   - *Consumed by CP:* Property 1 (`admitted/CP-W1-155.md:10-12`) allows arbitrary $K$-linear maps at each site. Downstream proofs apply site-local $K$-linear maps with unbounded archimedean and non-$v$-adic norms: e.g., $v$-adic Taylor column-translation matrices $A_{v,i,a}$ over $K$ with *"No global norm bound on these matrices is imposed"* (`admitted/CP-W1-153.md:38,58,101`; `admitted/CP-W1-155.md:48-50,80`; `admitted/CP-W1-187.md:49-51,99`; `admitted/CP-W1-193.md:51-53,111`), coefficient/probe generators (`admitted/CP-W1-152.md:47`), and $(R_*^{\otimes n})^{-1}$ (`admitted/CP-W1-152.md:54`).
   - *Transcribed claim:* `TARGET_CROSSING_PRICE.md:33` asserts monotonicity for every `Layout.Res`, while `TARGET_CROSSING_PRICE.md:189` writes: *"`Layout.Res` is a product of site-local kernels (`Tensor/Layout:167–181`). Their entries have trivial absolute value $\le 1$."* Under the trivial valuation on $K$ ($|0|_{\mathrm{triv}}=0$, $|x|_{\mathrm{triv}}=1$ for $x\in K^\times$; cf. `TARGET_CROSSING_PRICE.md:175` *"use trivial scalar valuation"*), every entry in $K$ satisfies $|x|_{\mathrm{triv}} \le 1$, so all sitewise $K$-linear maps are permitted. If `Layout.Res` instead constrained entries under any nontrivial norm or integrality condition, `CP-W1-152:47,54` and `CP-W1-153:58` would fail. Because `Tensor/Layout:167-181` and `Price/Defs:22-76` are unstaged, confirming that `ColdPrice K` instantiates `Layout.Res` with the trivial valuation on $K$ is `UNVERIFIED_EXTERNAL_INPUT`.

4. **[`UNVERIFIED_EXTERNAL_INPUT`] Grouping of tensor indices at coincident planar sites:**
   - *Consumed by CP:* `admitted/CP-W1-152.md:10` and `admitted/CP-W1-155.md:10` specify *"grouping indices at coincident points... A restriction applies a linear map at each site."* This is load-bearing when moving sites coalesce and a single linear map acts jointly across the coalesced indices: coalescing $L, M$ at $(2\ell, 2t)$ in `admitted/CP-W1-154.md:92`, or coalescing $L, M$ at $J_0$ in `admitted/CP-W1-187.md:129-132` and `admitted/CP-W1-193.md:141-144`.
   - *Transcribed claim:* `TARGET_CROSSING_PRICE.md:19,33,189` distinguishes sites from legs (*"Powers group corresponding sites"*, *"site-local kernels"*, *"moving a finite leg $Y$ by $d$"*), which matches if `Layout` groups legs by planar point or permits zero-cost merging/splitting of coincident legs via `Layout.Res`; verifying this in unstaged `Tensor/Layout` is `UNVERIFIED_EXTERNAL_INPUT`.

5. **[Unstaged CP Lemmas] Indirect discharge of joint convexity (`CLM-CP-W1-150`) and residue-lift rules (`CLM-CP-W1-147..150`):**
   - `admitted/CP-W1-152.md:14,49-54` critically consumes joint convexity under simultaneous linear motion of two fixed-size indices (`CLM-CP-W1-150`) so that moving $L, M$ of large dimension $D^n$ vertically by $t$ pays $5eX$ rather than $2tn\log D$ (where $\log D \sim H$ or $T \ge H^u$). `admitted/CP-W1-154.md:59-60` (and `admitted/CP-W1-155.md:97`, `admitted/CP-W1-187.md:126`, `admitted/CP-W1-193.md:138`) consumes `CLM-CP-W1-148..150` for $L_\Omega$. `W1.crossingPrice` (`TARGET_CROSSING_PRICE.md:33-35`) does not state joint convexity or $L_\Omega$ directly; it discharges them only conditionally on the unstaged proofs of `CLM-CP-W1-148..150` from the `155:10-17` Global Hypothesis (`UNVERIFIED_EXTERNAL_INPUT`).

6. **[Internal CP Text Discrepancy, Repaired by `CP-W1-200`] Unsplit helper-padding wording in `admitted/CP-W1-193.md:128`:**
   - `admitted/CP-W1-193.md:128` (called by `admitted/CP-W1-198.md:67`) writes *"zero-padding the helper columns at $M$ to a common size if needed"* when invoking `CLM-CP-W1-152`. Because `admitted/CP-W1-198.md:120` has helper Taylor column counts $d_i > d_c$ ($J_0$ vs $j_0 = \lfloor J_0/2\rfloor$), zero-padding to $\max_i d_i > d_c$ without column-splitting does not match `admitted/CP-W1-152.md:37`'s common width $d_c$ without altering the target $d_c$-wire.
   - `admitted/CP-W1-200.md:10-18` (and `admitted/CP-W1-152.md:47`) explicitly patches `193:128` by splitting each $r \times d_i$ helper at $M$ into $\lceil d_i/d_c\rceil$ blocks of width $d_c$ via site-local $\{0,1\}$ linear maps $(y,i,j)\mapsto(y,i,\lfloor j/d_c\rfloor,j\bmod d_c)$ and $(y,i,h,k)\mapsto(y,i,hd_c+k)$ (zero on padding, identity on spare target block and position tags). Both $U$ and $Y_0$ are bi-restrictive with their split forms, preserving $H(U)$, $H(Y_0)$, $d_c$, $P$, and $Z$ with zero interface slack.

7. **[Standalone Gate-D & Paper Mechanism Gaps + `UNVERIFIED_EXTERNAL_INPUT`] `ArchOnly ⇒ F` and §2 reconstruction:**
   - In `TARGET_CROSSING_PRICE.md:28,51`, `CoreIff.lean` (`M ↔ F ↔ Selected ↔ ArchOnly`) is **not** standalone: `ArchOnly ⇒ F` invokes `Price.Height.archOnly_height` across 29 unstaged OAI modules (558 OAI declarations; one-sentence sketch at `TARGET_CROSSING_PRICE.md:177`) — `UNVERIFIED_EXTERNAL_INPUT`.
   - In `TARGET_CROSSING_PRICE.md:195`, the claim that `M ↔ F ↔ Selected ↔ ArchOnly` localizes on paper to a fixed nonempty four-site support bound cannot be checked for `ArchOnly ⇒ F` without unstaged `Price/Height/Obstruction.lean` (`UNVERIFIED_EXTERNAL_INPUT`), and as `TARGET_CROSSING_PRICE.md:197` itself notes, a fixed 4-site functional cannot discharge the CP Global Hypothesis anyway because `CP-W1-152/154/155/181/187/189/193/198` vary site coordinates with parameters ($C_m, C_+, t$) and add auxiliary triangle/packet/apex sites.
   - All raw Lean audit/custody claims (`TARGET_CROSSING_PRICE.md:12-128`), the §2 source-guided reconstruction (`TARGET_CROSSING_PRICE.md:134-178`), and all finite Python verifier mentions (`admitted/CP-W1-152.md:72`, `153:85`, `154:131`, `155:110`, `181:153`, `187:148`, `189:183`, `193:164`, `198:199`, `199:90`, `200:25`) are unstaged / unexecuted (`UNVERIFIED_EXTERNAL_INPUT` / `UNEXECUTED_WITNESS`).

---

## 3. Checked vs Unchecked Files/Interfaces & Hardest Mismatch Axes Attempted

### Checked Files (Staged, Read in Full)
- `TARGET_CROSSING_PRICE.md:1-238`
- `admitted/CP-W1-152.md:1-106`, `admitted/CP-W1-153.md:1-119`, `admitted/CP-W1-154.md:1-165`, `admitted/CP-W1-155.md:1-144`
- `admitted/CP-W1-181.md:1-187`, `admitted/CP-W1-187.md:1-182`, `admitted/CP-W1-189.md:1-217`
- `admitted/CP-W1-193.md:1-198`, `admitted/CP-W1-198.md:1-233`, `admitted/CP-W1-199.md:1-120`, `admitted/CP-W1-200.md:1-55`

### Unchecked / Unstaged Files & Interfaces (`UNVERIFIED_EXTERNAL_INPUT` / `UNEXECUTED_WITNESS`)
- Unstaged OAI & scratch Lean sources: `Close.lean`, `Price/Defs.lean`, `Price/Height/Spec.lean`, `Price/Height/Obstruction.lean`, `Price/Height/Amp.lean`, `Price/HeightProfile.lean`, `Price/TensorHeight.lean`, `Arith/Place/Defs.lean`, `Tensor/Layout.lean`, `Tensor/Flat/Defs.lean`, `Bridge.lean`, `Transfer.lean`, `Quad.lean`, `CoreIff.lean`, `Audit.lean`, `Check.lean`, and all 205 OAI modules listed in `TARGET_CROSSING_PRICE.md:60-86`.
- Unstaged upstream CP checkpoints consumed by staged files: `CLM-CP-W1-115..117`, `126..127`, `137`, `140..143`, `145`, `147..151`, `157`, `159`, `161..169`, `179..180`, `183..184`, `186`, `188`, `192`, `194`, `196..197`.
- Unstaged Python scripts `scripts/verify_cp_w1_{152,153,154,155,181,187,189,193,198,199,200}.py` (`UNEXECUTED_WITNESS`).

### Hardest Mismatch Axes Attempted and Outcomes
1. **Field $K$ (`Subfield ℂ` with $i \in K$ vs arbitrary number field $F$ and Galois conjugates in `W1.pull`):** *Survived.* `CP-W1-155/181/187/189/193/198` only invoke the Global Hypothesis at $K = F(\sqrt{-1})$ (or $\mathbb Q(j,\sqrt{-1})$ in `189:148`, `198:158`), which already embeds as a `Subfield ℂ` containing $i$. Moreover, in `W1.allFields` (`TARGET_CROSSING_PRICE.md:30-31`), any field embedding $f : K \hookrightarrow \mathbb C$ is an isomorphism onto $f(K)$ preserving all $[K:\mathbb Q]$ places of $K$ (even when $K/\mathbb Q$ is non-Galois), and `W1.pull` pushes $K$-valued witnesses $Z_v$ *forward* into $E = f(K)(i)$ with $\sum_{w \mid v} n_{E,w} = n_{K,v}$, requiring no projection from $E$ to $K$.
2. **Place weights $n_v$ and local norms $F_v$ (Mathlib adic power $1/(ef)$ and complex archimedean places):** *Survived.* Mathlib's $\mathfrak p$-adic valuation satisfies $|p| = (N\mathfrak p)^{-e} = p^{-ef}$, so raising to $1/(ef)$ gives $|p|_v = p^{-1}$ (extending the rational $p$-adic absolute value, matching full rational powers $\ell^{b'}$ in `admitted/CP-W1-153.md:35,65`). At infinity, `InfinitePlace` uses standard modulus $|\sigma(x)|$ with `mult` $\in \{1,2\}$, $n_v = \deg(v)/[K:\mathbb Q]$, finite max-entry norm, and infinite Euclidean norm $\sqrt{\sum_x |T_x|_v^2}$, matching `admitted/CP-W1-153.md:8,74` and the product formula identically.
3. **Quantifier order on $m$, place-dependence of $Z_v$, zero residuals, and dyadic places in `W1.Selected`:** *Survived.* `W1.Selected` (`TARGET_CROSSING_PRICE.md:19,21-22,25`) quantifies `∃ᶠ m : ℕ in atTop` (common $m$ across $v \in s \cup \infty$, equivalent to arbitrarily large positive integers $m$), permits a **separate** $Z_v$ over $K$ at each place $v \in s \cup \infty$ (matching placewise minimizing probes in `admitted/CP-W1-153.md:58,70`), handles $Z_v = 0$ via `H.val = ⊥` and $A_v = 0$ via $F_v(0) = 0 \le e^{m r_v}$, and even drops the requirement that $s$ contain dyadic places when $T$ is integral above $2$ (strictly stronger than `admitted/CP-W1-155.md:13-17`).
4. **Super-polylog $\Psi(d)$ and unbounded amplification $T \ge H^u$ in `CP-W1-181/187/189/193/198`:** *Survived.* Neither $\Psi(d)$ nor $T \ge H^u$ alters the tensor-price hypothesis (`admitted/CP-W1-181.md:8-18`, `187:8-18`, `189:8-18`, `193:8-18`, `198:8-18` are byte-identical to `155:8-18`). `W1.Selected` imposes zero dimension surcharge as $|X| \sim e^{10mXT}$ grows; the Euclidean norm factor $\frac{1}{2}\log|X| \le (\log m + 10mXT)/2$ is absorbed by $h = TH$ (`admitted/CP-W1-187.md:107-111`, `193:119-123`).
5. **`F ⇒ M` weak-approximation and threshold constants (`TARGET_CROSSING_PRICE.md:179-185`) and `ArchOnly` at $m=0$ (`TARGET_CROSSING_PRICE.md:26`):** *Survived.* At $m=0 \in \mathbb N$, $E = 1, Z = 0$ satisfies $F_v(1) = 1 \le e^0$ and $H(0) = \bot \le 0$, so `ArchOnly` has no $m=0$ edge bug. In `F ⇒ M`, distinct $v \in S_\infty$ are inequivalent archimedean places (conjugate embeddings already identified), so Artin–Whaples weak approximation applies; the infinite-place error bound $2^n \cdot 2^{n-k} \cdot 3^k < 2^{(2+\theta)n} = e^{n(2+\theta)\ln 2}$ and binomial high-tail cancellation yielding $\theta g \ge 2b+1$ and saving $\eta n - 3b > 0$ verify exactly.
6. **Width `W1.quad` vs arbitrary site sets in $\Omega$, `IsBlock` lower bound in §1, and `Layout.Res` valuation:** *Broke literal closure from §1 transcription alone* (yielding Findings 1–4 in Section 2).

---

## 4. Sharp Concrete Alignment & Refutation Tests (Algebraic Proofs)

### Test 1: Exact Sign-Free & Integer-Arithmetic Verification of the $3\times 4$ Weighted-Log-Rank Counterexample (`TARGET_CROSSING_PRICE.md:213`)
Let $S = \{p_1,p_2,p_3,p_4\} = \{(0,0),(3,0),(3,4),(0,4)\}$, so $w = \frac{1}{2}(3+4+3+4) = 7$ and $d(p_1,p_3) = 5$. Let $\mathcal C$ be the $7$ nontrivial unordered bipartitions of $\{1,2,3,4\}$, and consider **any** real weights $(\alpha_C)_{C\in\mathcal C} \in \mathbb R^{\mathcal C}$ (no nonnegativity $\alpha_C \ge 0$ assumed) defining $H(T) = \sum_{C\in\mathcal C} \alpha_C \ln\operatorname{rank}_C(T)$.
1. Any nonzero pure tensor $P = v_1\otimes v_2\otimes v_3\otimes v_4$ has $\operatorname{rank}_C(P) = 1$ for all $C\in\mathcal C$, so $H(P) = 0$.
2. The 4-site binary shared label $L_2 = e_{0000} + e_{1111} = P_0 \oplus P_1$ has $\operatorname{rank}_C(L_2) = 2$ for all $C\in\mathcal C$, while the exact 4-site block law gives $H(L_2) = 7\ln(e^0 + e^0) = 7\ln 2$, forcing $\sum_{C\in\mathcal C} \alpha_C = 7$.
3. The binary diagonal wire $W_{13} = I_2^{p_1 p_3} \otimes e_0^{(2)} \otimes e_0^{(4)}$ has price $5\ln 2$ and $\operatorname{rank}_C(W_{13}) = 2$ on $\mathcal S_{13} = \{\{1\}|\{2,3,4\}, \{3\}|\{1,2,4\}, \{1,2\}|\{3,4\}, \{1,4\}|\{2,3\}\}$ and $1$ on $\mathcal C \setminus \mathcal S_{13}$, forcing $\sum_{C\in\mathcal S_{13}} \alpha_C = 5$ and hence $\sum_{C\notin\mathcal S_{13}} \alpha_C = 7 - 5 = 2$.
4. For the 4-site block direct sum $T = W_{13} \oplus P$, disjointness of supports at all $4$ sites makes every nontrivial flattening $A\mid B$ ($A,B \ne \varnothing$) a matrix direct sum, so $\operatorname{rank}_C(T) = \operatorname{rank}_C(W_{13}) + 1$, equals $3$ on $\mathcal S_{13}$ and $2$ on $\mathcal C\setminus\mathcal S_{13}$. Thus, regardless of individual signs of $\alpha_C$:
   $$\sum_{C\in\mathcal C} \alpha_C \ln\operatorname{rank}_C(T) = 5\ln 3 + 2\ln 2, \qquad H_{\text{block}}(T) = 7\ln\!\left(e^{\frac{5\ln 2}{7}} + e^0\right) = 7\ln\!\left(1 + 2^{5/7}\right).$$
5. *Strict inequality (two independent proofs):*
   - *Convexity:* $f(x) = \ln(1+e^x)$ has $f''(x) = e^x/(1+e^x)^2 > 0$, so $\frac{5}{7}f(\ln 2) + \frac{2}{7}f(0) > f(\frac{5}{7}\ln 2)$, i.e., $5\ln 3 + 2\ln 2 > 7\ln(1+2^{5/7})$.
   - *Exact integer arithmetic:* Since $2^5 \cdot 3^7 = 32 \cdot 2187 = 69984 < 78125 = 5^7$, we have $2^{5/7} < 5/3$, so $1 + 2^{5/7} < 8/3$. Raising to the $7$-th power gives
     $$\left(1 + 2^{5/7}\right)^7 < \frac{8^7}{3^7} = \frac{2^{21}}{3^7} = \frac{2097152}{2187} < 972 = 3^5 \cdot 2^2 \quad (\text{as } 972 \cdot 2187 = 4 \cdot 3^{12} = 2125764 > 2097152).$$
     Taking natural logarithms yields $7\ln(1+2^{5/7}) < 5\ln 3 + 2\ln 2$.

### Test 2: Concrete Non-Convex 4-Point Witness Showing `W1.quad` Alone Does Not Supply General `Flat.width` (`TARGET_CROSSING_PRICE.md:35,191`)
Take the triangle vertices $a = (-1,0)$, $b = (2\ell, 2t)$, $c = (2\ell+G, 0)$ of $\Omega$ together with the active interior site $d = M = (2\ell, t)$ (`admitted/CP-W1-154.md:17-19,92`) for $\ell = 1/100, G \ge 2, t \in (0,1]$. Because $d = \frac{1}{2}b + \frac{\ell}{1+2\ell+G} a + \frac{1+\ell}{1+2\ell+G} c$ lies strictly inside $\triangle abc$, **none** of the three segment pairs $(ac, bd)$, $(ab, cd)$, or $(ad, bc)$ intersect, and $\frac{1}{2}(d(a,b)+d(b,c)+d(c,d)+d(d,a)) > \frac{1}{2}(d(a,b)+d(b,c)+d(c,a)) = W = \frac{1}{2}\mathrm{Perim}(\operatorname{conv}\{a,b,c,d\})$. Thus `W1.quad` (`TARGET_CROSSING_PRICE.md:35`) is inapplicable to $\{a,b,c,d\}$ under every permutation of its four arguments, confirming that the un-replayed Cauchy perimeter step (`TARGET_CROSSING_PRICE.md:191`) is genuinely required for `CP-W1-154/155/187/193`.

---

```yaml
completion_record:
  proved: "[implication | independent_audit | class] Blind Carbon alignment audit of b0ebb4cb W1.crossingPrice vs CP-W1-152..200 verified field/norm/weight/quantifier/super-polylog compatibility, CP-W1-200 width-splitting, F=>M=>Selected=>ArchOnly on paper, and 2-family signed-weight 3x4 log-rank refutation (5 ln 3 + 2 ln 2 > 7 ln(1+2^(5/7)), Python-verified)."
  open_assumptions: "OBS-W1-TENSOR stays OPEN pending operator MANIFEST.json decision (Gate C) or standalone all-layout ColdPrice + ArchOnly (Gate D) and Lean verification of 3 unstaged OAI pins: Flat.width general Cauchy perimeter, ColdPrice IsBlock lower bound + product additivity, and Layout.Res trivial valuation + coincident-leg grouping (plus unstaged CP-W1-147..150)."
  hunches: "none"
  refuted: "Weighted-log-rank surrogate on 3x4 rectangle (even with arbitrary real weights, 2-family + executed); W1.quad alone on interior-point 4-tuple {(-1,0),(2l,2t),(2l+G,0),(2l,t)} inside Omega; fixed 4-site localization for moving-site CP Global Hypothesis."
  do_not_redo: "Do not claim W1.crossingPrice literally closes OBS-W1-TENSOR without verifying the 3 isolated Lean pins and resolving MANIFEST.json; do not search for weighted-log-rank surrogates."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "HIGH — isolates exact 3 Lean interface pins for W1.crossingPrice and seals the 3x4 signed-weight log-rank barrier."
  audit_needed: "1-minute AWS Lean 4.34.1 pin check on Flat.width / ColdPrice / Layout.Res if operator admits or ports exists_price."
  next_attack: "Pivot Wall 1 lab onto OBS-W1-PRICE (ANCHOR-ABC) while awaiting operator MANIFEST.json decision."
  deliverables_sha256:
    report: "attacks/wave-23/carbon_w23_w1_crossingprice_alignment.md detached"
    verifier: "none"
    inbox: "none"
```
