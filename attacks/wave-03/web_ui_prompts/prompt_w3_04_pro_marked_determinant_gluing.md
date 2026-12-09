# Stage-B Wave 3 · New Pro Campaign `W3-04` (+ `statements_only.tar`): Global Marked-Determinant Comparison on Original Kummer Endpoints & Breaking the Dual Gluing Obstructions

**Attached Archive:** `statements_only.tar` (41 Lean 4 statement files, 7,424 lines; inspect `AbcInequalityRationals.lean`, `AbcInequalityRelative.lean`, `VojtaConjecture.lean`, `FueterPolyaConjecture.lean`, `EffectiveFaltingsCosets.lean`, `EffectiveRoth.lean`, `BombieriLangHeights.lean`).
**Operating Context & Filter Rule:** Assume all 41 archived Lean statements are mathematically sound. Strictly enforce the **Pure-Mathematical Filter Rule**: never reject a mathematical architecture for Mathlib/formalization reasons; ONLY mathematical proofs, exact computations, explicit counterexamples, and proved obstructions count.

---

## Verified Baseline & Exact Controls From Waves 1–2B

Independent audits across Waves 1–2B have established four sharp controls that ANY candidate global "right definition" / marked-determinant comparison for $abc$ and Vojta MUST survive:

1. **Exact Marked Weight-4 Kummer Coefficient System (`RA23` / `W2B-05` verified):**
   - Ambient coefficient object: $\operatorname{Sym}^4 H_{012}(1)$ of rank $35$ with three marking coordinates and rank-$15$ pure-top quotient; unique integral Galois-equivariant curvature detector $\tau$ kills monomials containing a bottom Tate generator and takes values $(72, 84, 89, 0)$ on pure-top multiplicity types $(4, 31, 22, 211)$ ($\gcd=1$). On $e_m=(1-m)e_i+me_j$, $\tau(e_m^4) = 6(m+2)(m+1)(m-2)(m-3)$, so the fifth difference maps to $720(w_j - w_i)$ and the 3-edge sum telescopes to $0$.
   - **Canonical section domain trap:** On the balanced interpolation $q_i = (t u^i)^2$ ($q_0 q_2 = q_1^2$), $\ell = e_0 - 2e_1 + e_2$ is invariant with $\tau(\ell^4) = 54$, giving a section $j/54$ over $\mathbb{Z}[1/6]$. **However**, RA23 permits arbitrary equal-depth $t_i$, and in $\mathbb{Q}_7$ taking $(t_0,t_1,t_2)=(7, 7\cdot 8, 7\cdot 8^3)$ ($q_i=t_i^2$) gives $q_0 q_2/q_1^2 = 64$ with $v_7(\log 64)=1 \neq 0$, killing this invariant lift even rationally!
   - **Exact contact-depth index growth (`W2B-05`):** On the AP34/AP35 Tate chart ($w_4(t) = -8\kappa(\mathcal{P}_4(t))$, $\log\mathcal{P}_4(t) = 2\sum_{n\ge 1,\text{ odd}} \frac{\sigma_5(n)}{n} t^n$), for $d = v_p(t) \ge 1$ the torsion-free integral Kummer pair $(\kappa(t), 72 w_4(t))$ has exact cokernel index **$[\mathbb{Z}_p^2 : \operatorname{im}] = p^{v_p(d) + s_p}$** where **$s_2 = d+5,\ s_3 = d+1,\ s_p = d-1\ (p\ge 5)$** — verified at $y_{16}\ (p=2,d=4,\text{SNF}(2,9), 2^{11})$, $y_{32}\ (p=2,d=6,\text{SNF}(1,11), 2^{12})$, $y_{54}\ (p=3,d=6,\text{SNF}(0,8), 3^8)$, and $y_{64}\ (p=2,d=8,\text{SNF}(3,13), 2^{16})$! Thus the local log index grows linearly as $(d + v_p(d))\log p$!
   - **Direction-of-change trap:** Enlarging the target lattice cannot reduce divisibility by $p^{s_p}$; making the image primitive requires shrinking the target along that direction or dividing the image generator and pricing the $s_p \log p$ cost.

2. **Conductor-15 Exact Frey Control (`W2B-05`):**
   - For $(a,b,c) = (1, 15, 16)$, the Frey curve $z^2+xz = x^3+4x^2+x$ has $\Delta_{\min}=225$, conductor $N=15$, genus $g(X_0(15))=1$, and **$m_f = 1$**. Thus $|v_2(1/16)|\log 2 = 4\log 2 > 0$ whereas $\log m_f - 2\log 15 = -2\log 15 < 0$, refuting any literal identification of omitted local valuation magnitude with $\log m_f - 2\log N_E$.

3. **The Dual Global Gluing Obstructions (`Brief #1` + `W2-04`):**
   - **Brief #1 (Level-42 Structural Separation):** On $J_0(42)$, replacing $H = H_1(X_0(42),\mathbb{Z})$ by $H' = \frac12 F \oplus (L + 2L^\#)$ preserves the rational polarized Hecke space, the selected optimal curve `42a1`, the Frey model `42a2`, and ALL odd-prime integral lattices, while changing the projector denominator from **$4$ to $1$** (trivializing the global discriminant gluing group $H/(F+L) \simeq (\mathbb{Z}/4)^2$).
   - **`W2-04` (Integral Frobenius-Lift Counterfamily):** For $m = 7^k$, $T_m = \mathbb{Z}[t]/(t(t-m))$ has commuting Frobenius lifts $\varphi_\ell$ at EVERY prime, fixed bad-prime support $\{7\}$, and Euclidean norm-1 orthogonal projection $e = t/m$, yet denominator $m = 7^k$ and covolume $m$!

4. **Verified 7-Edge Constant Spine in `statements_only.tar` (`W2-08` + Carbon Audit):**
   - The 41 archive files contain two identical `constantZero` towers (`FueterPolyaConjecture.lean` and `EffectiveFaltingsCosets.lean`) sandwiched strictly by **$T_6(1000 k^8 + 4) \le Z(k) \le T_6(1000 k^8 + 5)$** (tower-6 with $q^8\log q$ diagonal), a universal `jump` envelope **`jump^[j] vojtaConst b <= ack (12+j) (b+5)`**, a certified 7-edge full-file DAG (`34` minimal sources, including `R7: EffectiveSubspace => EffectiveRidout`), AND a sharp contrast between tower-5 `VojtaConjecture` / tower-3 `AbcInequalityRationals` / single-exp `EffectiveRoth` vs. tower-6 `constantZero` and `ack 19/21` `BombieriLangHeights`.

---

## Wave 3 Mega-Frontier Task (Target >90 Minutes Deep Construction / Proof)

**Core Question:** *Can a higher marked coordinate (using the actual marked endpoints and the bottom-Tate subspace killed by $\tau$) realize an integral comparison on the **SAME global determinant line** bounding $J_y$ against a globally bounded reference regulator $R_y$ while paying the exact local cost $(v_p(d)+s_p)\log p$ AND canonically separating BOTH Brief #1's $H$ vs. $H'$ AND `W2-04`'s $T_{7^k}$ — OR can we prove a rigorous negative theorem $D_y + E_y \ge c_0 h$ closing an explicit class of higher-coordinate marked-determinant maps?*

Deliver four rigorously integrated parts:

### Part A — Global Marked-Determinant Comparison on the Same Determinant Line
Start with the actual marked endpoint classes and the subspace of $\operatorname{Sym}^4 H_{012}(1)$ containing a bottom Tate generator (which $\tau$ kills!). For a coprime triple $(a,b,c)$ ($a+b=c$, $y=a/c$, $h=\log c$, $\Delta(y) = h - \log\operatorname{rad}(abc)$):
1. Construct (or rigorously formalize the exact candidate class for) an integral comparison on the **same determinant line** at EVERY finite and infinite place (with all markings specified globally, NOT merely on a single local Tate chart!), seeking a fixed $w > 0$ and reference $R_y$ with $\log\operatorname{covol} R_y \ge -C$ such that:
   $$\log\operatorname{covol} J_y \le -w\,\Delta(y) + E_y, \qquad \log\operatorname{covol} R_y \le \log\operatorname{covol} J_y + D_y, \qquad \frac{D_y + E_y}{w} \le \varepsilon h + C_\varepsilon$$
   on an explicit unbounded infinite family (e.g., $y_A = (A^2-1, 1, A^2)$ or general equal-depth triples including the $\mathbb{Q}_7$ counterexample $(7, 7\cdot 8, 7\cdot 8^3)$!).
2. **Explicitly account for ALL FOUR controls:**
   - Trace exactly where your higher coordinate pays (or cancels!) the proved local Kummer index cost $(v_p(d) + s_p)\log p$ at $y_{16}, y_{32}, y_{54}, y_{64}$;
   - Verify exact consistency (no sign contradiction!) on the conductor-15 control $(1, 15, 16)$ ($m_f = 1$, $4\log 2$ vs. $-2\log 15$);
   - Handle the general equal-depth case $(t_0, t_1, t_2) = (7, 7\cdot 8, 7\cdot 8^3)$ where $q_0 q_2 / q_1^2 = 64 \neq 1$ kills the `1/54` section!
3. **Positive OR Sharp Negative Verdict:** Either prove $(D_y + E_y)/w \le \varepsilon h + C_\varepsilon$ on an explicit unbounded family, **OR** prove a clean negative theorem $D_y + E_y \ge c_0 h$ (with explicit $c_0 > 0$) for every map in a precisely defined class of endpoint-preserving higher-coordinate maps on $\operatorname{Sym}^4 H_{012}(1)$!

### Part B — Breaking the Dual Gluing Obstructions (`Brief #1` + `W2-04`) With One Unified Root Invariant
Formulate a **concrete mathematical axiom / integral structure** (explicitly avoiding the already-refuted "fixed rank + Gorenstein duality", "commuting Frobenius lifts + fixed bad-prime support + norm-1 projector", and "identical odd-prime lattices + elliptic curve" hypotheses!) that:
1. Explicitly distinguishes $H = H_1(X_0(42),\mathbb{Z})$ (denominator $4$) from $H' = \frac12 F \oplus (L+2L^\#)$ (denominator $1$) by a **computable global invariant** not depending on already knowing $m_f$;
2. Explicitly rejects `W2-04`'s infinite Frobenius-lift counterfamily $T_{7^k} = \mathbb{Z}[t]/(t(t-7^k))$ (explaining which exact arithmetic property of genuine geometric/motivic realizations $T_{7^k}$ violates — e.g., discriminant multiplicity, Galois/monodromy irreducibility, Arakelov/height comparison, or positive-definite Hodge/Petersson metric compatibility!);
3. Connects cleanly to the `statements_only.tar` **constant spine** (`constantZero` $T_6(1000k^8)$ in `FueterPolyaConjecture.lean` / `EffectiveFaltingsCosets.lean`, tower-5 `VojtaConjecture.lean`, tower-3 `AbcInequalityRationals.lean`, and `AbcInequalityRelative.lean`'s discriminant term): test quantitatively whether your invariant naturally generates a single-mechanism constant hierarchy or proves that two distinct engines sit behind `EffectiveRoth` / `Abc` vs. `constantZero`!

### Part C — Explicit Check on `statements_only.tar` Constant Hierarchy
Inspect `AbcInequalityRationals.lean`, `AbcInequalityRelative.lean`, `VojtaConjecture.lean`, `FueterPolyaConjecture.lean`, and `EffectiveFaltingsCosets.lean` in the attached TAR. Verify whether `AbcInequalityRelative.lean` can or cannot be derived from `VojtaConjecture.lean` on $\mathbb{P}^1 \setminus \{0,1,\infty\}$ with exact constant-envelope tracking (checking the exact relative discriminant coefficient and tower height!), settling an open discrepancy in our 7-edge DAG!

### Part D — Exact Verification Script & Lean 4.34.1 Blueprint
Produce and run **BOTH**:
1. A self-contained Python verifier `verify_w3_04_marked_determinant.py` (with `w3_04_exact_results.json`) checking all local Smith forms ($y_{16}, y_{32}, y_{54}, y_{64}$), the $\mathbb{Q}_7$ equal-depth counterexample $(7, 7\cdot 8, 7\cdot 8^3)$, the conductor-15 control $(1,15,16)$, the Brief #1 $H$ vs. $H'$ invariant, the `W2-04` $T_{7^k}$ rejection, and the exact `AbcInequalityRelative` vs. `VojtaConjecture` constant comparison with `assert`s enabled.
2. A compiling Lean 4.34.1 blueprint `MarkedDeterminantGluing.lean` (`import Mathlib` at line 1 BEFORE module docstrings, `noncomputable section` where needed, ZERO `sorry` in proved lemmas!) formalizing your marked-determinant comparison (or negative theorem $D_y + E_y \ge c_0 h$) and gluing-separation invariant.
