# Wave 7 Slot W7-L1 — Full `[lean-direct]` Formalization of Hyperedge `E09-Joint` (`AbcInequalityFields ∧ AbcInequalityRationals → SzpiroConjectureSharp → SzpiroConjecture`)

You are attached the unmodified December 8, 2026 `statements_only.tar` archive (SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Mission & Locked Target Signatures (Gate-A v3 Concrete-Type Contract)
In our verified 41-file dependency graph, `SzpiroConjectureSharp.lean` is currently counted among the 33 minimal generating source SCCs because no *single* archive file implies both `SzpiroConjectureSharp.OverField` and `SzpiroConjectureSharp.OverRationals`. However, a complete two-source proof blueprint (detailed below) shows that the unmodified archive files satisfy the **exact full-file hyperedge `E09-Joint`**:

```lean
import Mathlib
import AbcInequalityFields
import AbcInequalityRationals
import SzpiroConjectureSharp
import SzpiroConjecture
```

Your primary deliverable is a single Lean `4.34.1` (+ Mathlib `v4.34.1` `d13f23b7`) file named **`DirectArrow_Abc_SzpiroSharp_Complete.lean`** (with `set_option autoImplicit false` and bounded `set_option maxHeartbeats 1600000` — NEVER `maxHeartbeats 0`) exporting as many of the following **EXACT locked signatures** directly against the unmodified archive imports as you can prove completely with ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`, and ZERO references to any archived lowercase `*.statement`:

1. **Target 1 (`OverField` from `AbcInequalityFields`):**
   ```lean
   theorem abcFields_implies_szpiroSharp_overField
       (h : AbcInequalityFields.Statement) :
       SzpiroConjectureSharp.OverField
   ```
2. **Target 2 (`OverRationals` Clause 1 — `X ≤ B^12` & `OverRationals` full from `AbcInequalityRationals`):**
   ```lean
   theorem abcRationals_implies_szpiroSharp_overRationals
       (h : AbcInequalityRationals.Statement) :
       SzpiroConjectureSharp.OverRationals
   ```
3. **Target 3 (Full `E09-Joint` Master Hyperedge — `33 → 32` Generating SCCs):**
   ```lean
   theorem e09_joint_abc_implies_szpiroSharp
       (hF : AbcInequalityFields.Statement)
       (hQ : AbcInequalityRationals.Statement) :
       SzpiroConjectureSharp.Statement
   ```
4. **Target 4 (Exact Chain to `SzpiroConjecture.Statement`):**
   ```lean
   theorem e09_joint_abc_implies_szpiro
       (hF : AbcInequalityFields.Statement)
       (hQ : AbcInequalityRationals.Statement) :
       SzpiroConjecture.Statement
   ```

## Exact Mathematical Blueprint (Inspect the Attached Unmodified `.lean` Files First!)

**CRITICAL:** Before writing a single line of Lean, unpack and read the EXACT literal definitions in `statements_only/AbcInequalityFields.lean`, `statements_only/AbcInequalityRationals.lean`, `statements_only/SzpiroConjectureSharp.lean`, and `statements_only/SzpiroConjecture.lean`! Note carefully:
- Do NOT edit any `statements_only/*.lean` file.
- In Mathlib 4, `∑` binds tighter than `+`. Always check every exact definition, namespace, coercion, and binder in the unmodified archive files.
- Check whether `AbcInequalityFields` and `SzpiroConjectureSharp` duplicate `absoluteLogHeight`, `logarithmicRadical`, etc. under different namespaces (they do! Prove exact definitional/propositional bridge lemmas converting between `AbcInequalityFields.AbcStatement.*` and `SzpiroConjectureSharp.*`).

### Part 1: `AbcInequalityFields.Statement → SzpiroConjectureSharp.OverField`
Let $F$ be a number field of degree $d = [F:\mathbb{Q}] \ge 1$, $m \in \mathbb{N}$, and $W : \texttt{WeierstrassCurve } F$ with $W.\Delta \neq 0$.
1. Verify first that for any $v$-minimal model $W'$ of $W$, $\operatorname{ord}_v(c_4(W')) \ge 0$, so $-\operatorname{ord}_v(j(W)) = \operatorname{ord}_v(\Delta(W')) - 3\operatorname{ord}_v(c_4(W')) \le \texttt{minDiscOrd}_v(W)$. Hence both `logMinDisc W ≤ naiveCurveHeight W` and `absoluteLogHeight (j W) ≤ naiveCurveHeight W` hold identically, reducing all three conjuncts of `OverField` to `GeneralisedSzpiroFieldSharpWith C` at $C(d, m) = 7 \cdot 2^{2^{((d+3)!)^{160}(36m+42)^2}} + 72$.
2. Set $x := j(W)/1728 = c_4^3/(1728\Delta) \in F$, so $x - 1 = c_6^2/(1728\Delta)$.
   - Handle $c_4 = 0$ or $c_6 = 0$ ($j \in \{0, 1728\}$) directly: checking $g_v$ gives `naiveCurveHeight W ≤ 12 log 2 + 6 log 3 + log 1728 < 72`.
   - For $x \notin \{0, 1\}$, apply `AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree` directly over $F$ (NO field extension!) at $n := 36m + 40$, $\varepsilon' := \frac{1}{n+1} = \frac{1}{36m+41}$, $C_{\mathrm{abc}} = 2^{2^{((d+3)!)^{160}(36m+42)^2}}$:
     - Exact slope identity: $\frac{6(1+\varepsilon')}{1 - 5\varepsilon'} = 6 + \frac{1}{m+1}$ and $\frac{6}{1-5\varepsilon'} \le \frac{41}{6} < 7$.
     - Local valuation audit at every finite place $v$ with $D_v = \texttt{minDiscOrd}_v(W)$, $A_v = \operatorname{ord}_v(c_{4,\min})$, $B_v = \operatorname{ord}_v(c_{6,\min})$, $E_v = \operatorname{ord}_v(1728) = 6e_2 + 3e_3$, $g_v = \min(3A_v, 2B_v, D_v + E_v)$:
       - At $v \nmid 6$ ($E_v = 0$): `IsModelAt` allows $F$-rational `VariableChange F`, so minimality forces $A_v \le 3$ or $B_v \le 5$. Prove $\Delta_v := (6 + \frac{1}{m+1})(r_v - \texttt{condExp}_v) + g_v \le 0$ for EVERY minimal triple $(A_v, B_v, D_v)$ with $c_4^3 - c_6^2 = 1728\Delta$.
       - At wild primes $v \mid 6$: $F$-rational `VariableChange` to short Weierstrass form $[0,0,0,-c_4/(48\pi_v^4), -c_6/(864\pi_v^6)]$ gives $A_v \le 3 + 4e_2 + e_3$ or $B_v \le 5 + 5e_2 + 3e_3$, bounding $\Delta_v \le 6e_2$ ($v\mid 2$) and $\Delta_v \le 4e_3$ ($v\mid 3$). Summing over $v \mid 6$ gives total additive constant $\le 6\log 2 + 4\log 3 + \log 1728 + \frac{7}{2}\log 2 \approx 18.434 < 72$.

### Part 2: `AbcInequalityRationals.Statement → SzpiroConjectureSharp.OverRationals`
For a globally minimal $W : \texttt{WeierstrassCurve } \mathbb{Z}$ with $W.\Delta \neq 0$, let $X = \max(|c_4|^3, c_6^2, 1728|\Delta|)$ and $g = \gcd(|c_4|^3, c_6^2, 1728|\Delta|)$. Apply `AbcInequalityRationals.Statement` at index $n + 5$ ($\varepsilon = \frac{1}{n+6}$, $K = T_3(12(n+5)+90)$) to $c_4^3/g, c_6^2/g, 1728\Delta/g$:
1. **Clause (1) `X ≤ B^12`:** Verify the prime-by-prime exponent accounting ($p \ge 5$: $v_p(g) > 0 \implies f_p = 2, v_p(g) \le 10$; $p=2,3$: $v_2(g) \le 20, v_3(g) \le 12$ absorbed by $6^{12}\cdot 36^6$; primes $p \nmid 6\Delta$ contribute $\le |c_4||c_6| \le X^{5/6}$), proving $X \le B^{12}$ literally against `SzpiroConjectureSharp.Corollaries.sizeRoot`.
2. **Clause (2) `faltingsHeightInt W ≤ Real.log B`:** Check the EXACT literal definition of `curveArea W` (`2 * ∫_ℂ ‖twoCubic W x‖⁻¹`) and `faltingsHeightInt W = -Real.log (curveArea W) / 2` in `SzpiroConjectureSharp.lean`. If the full complex-analytic Weierstrass $\wp$-uniformization / $\mathrm{SL}_2(\mathbb{Z})$ fundamental-domain area bound (`curveArea W_unit ≥ 47.63 > 1` — note that even a weaker elementary lower bound `curveArea W ≥ X^{-1/6}` suffices!) can be proved directly via an elementary change of variables on $\mathbb{C}$ (e.g., rescaling $x \mapsto r x$ and bounding $\int_{\mathbb{C}} |4x^3 + b_2 x^2 + 2b_4 x + b_6|^{-1}\,dx$ directly from below on a ball/annulus avoiding the 3 roots of `twoCubic W`, without needing modular forms at all!!), PROVE IT DIRECTLY IN LEAN!
   - **HINT (HUGE SHORTCUT FOR `faltingsHeightInt W ≤ Real.log B`):** Wait — check if an **elementary root-separation / disc integral lower bound** on `2 * ∫_ℂ ‖4x^3 + b_2 x^2 + 2b_4 x + b_6‖⁻¹` ALREADY gives `curveArea W ≥ X^{-1/6}` (i.e. `≥ (max(|c_4|^3, c_6^2, 1728|Δ|))^{-1/6}`)! For $4(x-r_1)(x-r_2)(x-r_3)$ shifted to $4(z-e_1)(z-e_2)(z-e_3)$ with $e_1+e_2+e_3=0$: the max root modulus $R = \max |e_i|$ satisfies $R \le c \cdot X^{1/6}$, and on the annulus $2R \le |z| \le 4R$, $|4(z-e_1)(z-e_2)(z-e_3)| \le 4 (5R)^3 = 500 R^3$ while the annulus area is $12\pi R^2$, giving $\int \ge \frac{24\pi}{500 R}$! Check the exact constant — if the elementary integral constant beats $1$ (or uses an optimal radius $r \approx 1.5 R$, or combines with $6^{12}$ margin already inside $B$ — note $B$ has a huge factor of $6$ from `6^{12}` inside $B^{12}$?!), check if you can prove `curveArea W ≥ B^{-2}` **completely elementarily** in Lean without any elliptic uniformization!
3. **Clause (3) `tamagawaProduct W ≤ (2*k)^(2^k) * B^(12/k)`:** Check the literal definition of `tamagawaProduct`, `localIndex`, and `ConductorCount.conductor` in `SzpiroConjectureSharp.lean` and prove the exact Kodaira/divisor inequality $\prod_{p\mid\Delta} c_p \le \prod_{p\mid\Delta} v_p(\Delta) \le (2k)^{2^k} (1728|\Delta|)^{1/k} \le (2k)^{2^k} B^{12/k}$!

## Strict Delivery Requirements
1. **Honesty & Exactness:** If every single clause closes cleanly in Lean, export all 4 master theorems. If any sub-clause (e.g., exact complex integral lower bound for `curveArea` or a missing Mathlib Kodaira/Neron bridge) genuinely blocks full closure, state the EXACT remaining sub-lemmas transparently AND prove EVERY completed clause + exact archive specialization in Lean with ZERO `sorry`!
2. **NO `lake`, `elan`, `curl`, `.zip`, or external connectors.**
3. **Mandatory Inline Output:** Include the **COMPLETE, VERBATIM** Lean file inside a single fenced ```` ```lean ```` block in your response, plus `#print axioms` commands for every exported theorem and a concise proof & verification table.
