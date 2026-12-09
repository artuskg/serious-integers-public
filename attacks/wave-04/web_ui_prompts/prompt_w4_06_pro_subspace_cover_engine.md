# Stage-B Wave 4 · New Pro Campaign `W4-06` (+ `statements_only.tar`): Deep Reverse-Engineering of the Core Height & Zero-Estimate Engine Behind `EffectiveSubspace.lean`, `AbcInequalityRelative.lean` (`C = 2^{B^8}`), and `constantZero` ($T_6(1000k^8)$)

**Attached Archive:** `statements_only.tar` (41 Lean 4 statement files; inspect `EffectiveSubspace.lean`, `EffectiveRoth.lean`, `EffectiveRidout.lean`, `AbcInequalityRationals.lean`, `AbcInequalityRelative.lean`, `AbcInequalityFields.lean`, `VojtaConjecture.lean`, `FueterPolyaConjecture.lean`, `EffectiveFaltingsCosets.lean`, `EffectiveFaltings.lean`, `EffectiveMordell.lean`, `EffectiveMordellSharp.lean`).
**Operating Context & Filter Rule:** Assume all 41 archived Lean statements are mathematically sound. Strictly follow the **Pure-Mathematical Filter Rule**: never down-weight any architecture for Mathlib/timeline reasons; ONLY mathematical proofs, exact computations, explicit counterexamples, and proved obstructions count.

---

## Verified Wave 1–3 Baseline (The Exact 3-Mechanism Spine Discovered by Fable + Astra + Carbon!)

Three waves of rigorous cross-family forensics on the 41-file archive have revealed an extraordinary quantitative structure:
1. **Verified Implication Cluster Around `EffectiveSubspace.lean`:**
   - `EffectiveSubspace.Statement ⇒ EffectiveRidout.Statement` universally for all $(d, t)$ (`R7`, Carbon);
   - `EffectiveSubspace.Statement ⇒ polynomial-exponent abc` ($\log b \le \max\{144, S_0(1+\log\operatorname{rad}(abc))\}$ with $S_0 = 2^{96^{76}\cdot 2^{14}}$, Fable `Theorem 1.1` + Astra PASS);
   - `EffectiveSubspace.Statement ⇒ all-cubics Roth` (for ALL irreducible cubics and ALL $(x,y)$, `W3-03` + Carbon upgrade, preserving single-exponential tier $E_1 \to E_1$!).
2. **Sharp Non-Implications & Exponential-Tier Structure:**
   - Direct `VojtaConjecture ⇒ AbcInequalityRelative` **FAILS** both on constant envelope ($T_5 \gg T_3$ already over $\mathbb{Q}$) AND structurally on `AllDegrees` (Vojta's $(\log(2[F:\mathbb{Q}]))^B(1+d_F)$ violates `AbcInequalityRelative.AllDegrees`'s degree-independent $d_F$-slopes as $[F:\mathbb{Q}]\to\infty$, `W3-04` + Carbon + Astra Lean proof!).
   - On the log-height scale, Fable + Astra proved that the 41 files separate into **distinct exponential-height signatures**:
     - **Tier 1 (Single-exponential on $\log H$):**
       - `EffectiveRoth.lean`: $\log y \ge 2^{2^{64}(n+1)^6(\lfloor\log_2(e(n+1))\rfloor+2)^5}(1+\log\|f\|_1)$;
       - `EffectiveSubspace.lean`: `singleBound r R d t = 2 ^ ((16 * (r + R + 1)) ^ (3 * r + 70) * 2 ^ 7 * (d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7)`!
     - **Tier 2 (Double-exponential on $\log H$ — `AllDegrees` slope-one `abc`!):**
       - `AbcInequalityRationals.lean`: $c \le T_3(12n+90)\cdot\operatorname{rad}(abc)^{1+1/(n+1)} \implies \log c \le T_2(12n+90)\log 2 + (1+1/(n+1))\log\operatorname{rad}(abc)$;
       - `AbcInequalityRelative.lean` (`AllDegrees`, `SlopeOneExplicit`): **`B = E = 2^{2^{13}(t+2)}`**, **`C = 2^{B^8}`** multiplying $(1 + \log[F:\mathbb{Q}])^E$!
       - `AbcInequalityRelative.lean` (`FixedRelativeDegree`): **`E = 2^{((r+3)!)^{160}(n+2)^2}`**, **`C = 2^E`**!
     - **Tier 3 (Tower-5 / Tower-6 / Tower-9 / Ackermann `13, 19, 21`):**
       - `VojtaConjecture.lean`: $T_5(10^{16}(b+1)^5)$ + outer $T_3$ in $j+2$;
       - `constantZero(k)` (shared identically by `FueterPolyaConjecture.lean` and `EffectiveFaltingsCosets.lean`): $T_6(1000k^8+4) < Z(k) < T_6(1000k^8+5)$ (`FueterPolya.termsConst` $\in [T_9(3{,}974{,}414), T_9(3{,}974{,}418))$).
3. **Fable's Unproved Wave 3 Hypothesis (TEST THIS RUTHLESSLY!):**
   Fable conjectured in §1 of his Wave 3 relay that **the slope-one `abc` engine (`C = 2^{B^8}, E = B = 2^{2^{13}(t+2)}`) IS the single-exponential `EffectiveSubspace` engine applied AFTER a finite cover of degree $2^{O(1/\varepsilon)}$ (e.g., Belyi / Kummer / modular / Chevalley–Weil ramified over $\{0,1,\infty\}$!)**, which would lift Tier 1 ($E_1$) to Tier 2 ($E_2$) by precisely ONE exponential!

---

## Wave 4 Mega-Frontier Task (Target >90 Minutes Deep Forensic & Mathematical Construction)

**Core Question:** *(1) What EXACT mathematical mechanism / proof architecture generates `EffectiveSubspace.lean`'s remarkably specific `singleBound` formula — especially $(16(r+R+1))^{3r+70}$ AND $(d+1)^7 (t+1)^6 (\log_2((d+1)(t+1))+1)^7$ — AND achieves an **EFFECTIVE** Subspace Theorem for a **SINGLE** point $x$ (whereas classical Schmidt–Schlickewei–Evertse is completely ineffective!)? AND (2) Can `EffectiveSubspace.Statement` composed with an explicit cover of degree $D = 2^{O(t)}$ actually PROVE `AbcInequalityRelative.lean`'s slope-one `AllDegrees` theorem (and match its exact `C = 2^{B^8}, E = B = 2^{2^{13}(t+2)}`!), OR does the cover-lifting hypothesis hit a provable mathematical obstruction (like Chevalley–Weil field-degree blowup or $d_F$ discriminant growth)?*

Deliver four rigorously integrated parts:

### Part A — Complete Forensic Dissection of `EffectiveSubspace.lean` (`singleBound`) & `EffectiveFaltings.lean` / `EffectiveMordell.lean`
1. Read `statements_only/EffectiveSubspace.lean` verbatim (every single definition: `singleBound`, `listHeight`, `Place` weights, `Frame`, `Selector`, and `Statement`) alongside `EffectiveFaltings.lean`, `EffectiveMordell.lean`, `EffectiveMordellSharp.lean`, `AbcInequalityFields.lean`, and `AbcInequalityRelative.lean`!
2. **Reverse-engineer EVERY factor of `EffectiveSubspace.singleBound`:**
   $$\text{exponent} = \bigl(16(r+R+1)\bigr)^{3r+70} \cdot 2^7 \cdot (d+1)^7 (t+1)^6 \bigl(\lfloor\log_2((d+1)(t+1))\rfloor + 1\bigr)^7.$$
   - Compare each individual exponent (`3r + 70`, base `16(r+R+1)`, `(d+1)^7`, `(t+1)^6`, `log^7`) against:
     - **Height-of-hyperplane / Grassmannian / Siegel-lemma / Roth-lemma / Dyson-lemma / Faltings-product-theorem** parameter counts!
     - **Why `3r + 70`?** (Wait: in an $r$-dimensional projective space $\mathbb{P}^{r-1}$, what geometric construction — e.g. $m$-fold product $(\mathbb{P}^{r-1})^m$, Grassmannian $\mathrm{Gr}(k, r)$, Hilbert–Samuel polynomial, or Wronskian/jet bundle of order $k$ — produces an exponential in **$3r + O(1)$** with base $16(r+R+1)$?!)
     - **Why `(t+1)^6` (SAME power `6` as `EffectiveRoth.lean`'s `(n+1)^6`!!)?!** Look at that coincidence: BOTH `EffectiveRoth.lean` (`(n+1)^6 log^5`) AND `EffectiveSubspace.lean` (`(t+1)^6 log^7`) share the **EXACT SAME exponent `6` on $1/\varepsilon$!!** Derive mathematically what shared quantitative engine (e.g., an auxiliary-function / second-moment / `isSpread_of_second_moment` / Arakelov / zero-estimate inequality with precision $\varepsilon = 1/(t+1)$!) produces **$(t+1)^6 \operatorname{polylog}(t+1)$** inside ONE single exponential of $\log H$!
   - Also check `EffectiveMordell.lean`, `EffectiveMordellSharp.lean`, and `EffectiveFaltings.lean`: what are THEIR exact constant towers, and do ANY of them share the exact `EffectiveSubspace` or `AbcInequalityRelative` constant signature?

### Part B — Rigorous Test of Fable's Cover-Lifting Conjecture: `EffectiveSubspace` + Degree-$2^{O(t)}$ Cover $\stackrel{?}{\Longrightarrow}$ `AbcInequalityRelative` (`SlopeOneExplicit`)
Test Fable's exact hypothesis mathematically and computationally!
1. Take a primitive triple $(a, b, c)$ ($a + b = c$) over a number field $F$ (arbitrary degree $[F:\mathbb{Q}]$!) with $y = a/c \in \mathbb{P}^1(F)\setminus\{0,1,\infty\}$.
2. Apply an explicit finite branched cover $\pi : X \to \mathbb{P}^1$ ramified ONLY over $\{0, 1, \infty\}$ (e.g., the **Fermat/Kummer cover** $u^m + v^m = 1$ of degree $m^2$ with $m \asymp 2^{O(t)}$, or **modular curve $X(2)$ / Belyi cover / Kodaira–Parshin family of curves** over $\mathbb{P}^1\setminus\{0,1,\infty\}$!):
   - By **Chevalley–Weil**, lifting $y \in \mathbb{P}^1(F)\setminus\{0,1,\infty\}$ to a point $\tilde{y} \in X(K)$ extends $F$ to a field $K/F$ of degree $[K:F] \le \deg(\pi)$ unramified outside $\operatorname{rad}_F(abc)$ (and primes dividing $\deg\pi$), with relative discriminant bounded cleanly in terms of $\operatorname{rad}_F(abc)$!
   - **NOW PLUG $\tilde{y}$ INTO `EffectiveSubspace.Statement` (OR `EffectiveMordell` / `EffectiveFaltings`!) AND TRACK EVERY SINGLE EXPONENT!!**
   - **CRITICAL CHECK #1 (Slope Reduction):** On $u^m + v^m = 1$ (or an $S$-unit / projective embedding of $X$ into $\mathbb{P}^{r-1}$), does applying `EffectiveSubspace.Statement` (whose fixed-slope bound is $\log b \le S_0(1+\log\operatorname{rad})$!) actually **DIVIDE the radical slope from $S_0$ down to $1 + 1/(t+1)$**, OR does Chevalley–Weil multiply the radical term by $[K:F]$ so the slope stays $> 1$ unless you use a **Kodaira–Parshin / Arakelov / Vojta** height comparison on the cover $X$?!
   - **CRITICAL CHECK #2 (`AllDegrees` vs. `FixedRelativeDegree`!):** Notice `AbcInequalityRelative.lean` has **TWO** explicit constant formulas:
     - `AllDegrees`: $B = E = 2^{2^{13}(t+2)}$, $C = 2^{B^8}$ multiplying $(1 + \log[F:\mathbb{Q}])^E$ (**NO factorial in $[F:\mathbb{Q}]$!**);
     - `FixedRelativeDegree`: $E = 2^{((r+3)!)^{160}(n+2)^2}$, $C = 2^E$!
     **EXPLAIN THIS STUNNING DIFFERENCE!!** Why does `FixedRelativeDegree` have $((r+3)!)^{160}$ (exact splitting-field factorial like `EffectiveSubspace`!), whereas `AllDegrees` has **$B = 2^{2^{13}(t+2)}$, $C = 2^{B^8}$** with **ZERO factorial in $[F:\mathbb{Q}]$**?!
   - Either **PROVE** a new genuine cover-to-`abc` theorem (deriving slope $1 + 1/(t+1)$ from `EffectiveSubspace.Statement` or `EffectiveMordell.lean` + Chevalley–Weil!), **OR** prove a **sharp cover-lifting obstruction** showing exactly why naive Kummer/Belyi covers + `EffectiveSubspace` cannot reduce slope $S_0 \to 1+\varepsilon$!

### Part C — Exact Cross-File Constant-Spine Map (`EffectiveFaltings`, `EffectiveMordell`, `AbcFields`, `AbcRelative`, `HeightConjecture`, `LangSilverman`)
Parse and tabulate the exact constant functions and quantifiers of ALL 10 files:
`EffectiveSubspace.lean`, `EffectiveRoth.lean`, `EffectiveRidout.lean`, `AbcInequalityRationals.lean`, `AbcInequalityFields.lean`, `AbcInequalityRelative.lean`, `EffectiveMordell.lean`, `EffectiveMordellSharp.lean`, `EffectiveFaltings.lean`, `HeightConjecture.lean`.
Identify EVERY genuine new full-file or partial implication among them (and catch any constant mismatch just like `Vojta ⇒ AbcRelative`!).

### Part D — Standalone Verification Script & Lean 4.34.1 Blueprint
**IMPORTANT PACKAGING NOTE:** Do **NOT** wrap your deliverables in a `.zip` file (enterprise Chrome blocks `.zip` downloads!). Deliver clean individual files:
1. `verify_w4_06_subspace_cover_engine.py` (with `w4_06_exact_results.json`): exact AST/constant parser across all 10 files from `statements_only.tar`, exact verification of your `singleBound` `(r, R, d, t)` scaling comparison, Chevalley–Weil cover-lifting height/slope computation on concrete triples $(a,b,c)$, and exact `B, C, E` comparison with `assert`s enabled.
2. `SubspaceCoverEngine.lean`: compiling Lean 4.34.1 blueprint (`import Mathlib` at line 1 BEFORE module docstrings, `noncomputable section`, ZERO `sorry` in proved lemmas!) formalizing your cover-lifting theorem or sharp obstruction and exact constant-envelope comparison!
