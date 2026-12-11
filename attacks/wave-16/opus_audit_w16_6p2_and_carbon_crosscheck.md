# Opus 5.5 Triple-Family Cross-Check: `W16-6P2` (GPT-6 Pro) and `Carbon Attack #1` (`6b532b5`)

**Date:** 2026-12-11 · **Auditor:** Claude Opus 5.5 (max effort), third model family · **Filter:** Pure-Mathematical Filter Rule. Only contradictions, explicit counterexamples and proved obstructions count. Verdicts are PROVED, REFUTED, QUALIFY and OPEN, with COMPUTED for finite recomputations and UNVERIFIABLE for material outside the repository.
**Verifier:** [`opus_audit_w16_6p2_and_carbon_crosscheck.py`](../checks/opus_audit_w16_6p2_and_carbon_crosscheck.py#L1-L39), 1674 lines, 78,865 bytes, SHA-256 `cb4e20b53ac24c6d07a340fe73f643d69ca81fc6ceda30c2238f58cd680348af`. It passes 10 of 10 mathematical stages in 1.81 s (1.81 s wall) and 16 of 16 `--selftest` controls in 0.64 s. The privacy stage runs again after the inbox submission.
**HEAD at freeze is `c3a2a91`.** The audited inputs were committed at `6b532b5`. The later commits add Wave 16 files (a prompt and another agent's Strand-B probe) and upgrade a timestamp proof. None changes a pinned input, and all 11 digests were re-verified at freeze.

## 0. Headline verdicts

1. **W16-6P2's exact algebra is correct throughout (PROVED / COMPUTED).** Every finite claim recomputes independently. This covers the counts 59 / 9 / 81 / 142 / 1,770 / 3,481 / 49 / 1,465, the permutation-character table, the $a$-function criterion and the four pure dimension-6 orbits (30 / 30 / 30 / 20). It also covers the sharp pair $(S_3,A_4)$, the 15-prime table with its local factors, the `11a1` data and $S_P=\log(21115451/2585)$.
2. **Integral torsion-freeness (response L79): PROVED.** The cokernel is $H^1$ of a simple bipartite graph. Unimodular elimination certifies it independently on all 49 incomparable orbits, the largest being 60 × 60. A planted $\mathbb Z/2$ is detected.
3. **Irrational pole order (response L10, L345–L374): PROVED, then sharpened and bounded here.**
   - **T-1:** a sign assignment $\sigma$ lies in $\mathcal A_{\rm mer}$ exactly when the oriented prime series $P_\sigma(s)=\sum\sigma_p\log p\,p^{-s}$ continues holomorphically past $s=1$.
   - **T-2:** $\mathcal A_{\rm mer}$ still contains assignments with $B_X=\Omega(X^{2\beta})$ for every $\beta<1$. Meromorphy near $s=1$ therefore yields no power saving.
   - W16-6P2's own greedy countermodel (response L490–L509) is **not** in $\mathcal A_{\rm mer}$. It has a logarithmic singularity at $s=1$.
4. **Class-$\mathcal C$ Gate-5 theorem (response L12, L445–L537): QUALIFY.** Orientation erasure is near-definitional. The substantive parts are PROVED: the Galois-character theorem, the $J_\pm$ witness, the scaling countermodel and the jet count. T-2 extends the scaling obstruction to $\mathcal C$ together with meromorphy.
5. **Carbon Theorem 1, the Habiro kill: QUALIFY.**
   - PROVED: the collapse, the bridge resultants, CRT $274\equiv-111$ and the colength.
   - REFUTED as stated: "`11a1` ↦ 0 ∈ $\widehat{\mathbb Z[q]}$". No ring map from $\mathbb Z[[q]]$ extends the identity on $\mathbb Z[q]$; the zero is an artifact of product truncation.
   - NIT: the jet count is off by one.
   - Scope: the kill holds only for $\mathbb Z$-valued readouts. Over a number-field base the constant $T$ decodes $\varepsilon_p$ at every five-cycle prime.
6. **Carbon Theorem 2, the Weil archimedean bulk cancellation: PROVED.** This includes tame $C_3$ inertia at 41959 with equal ramified factors. However, Carbon's **Gate-4 PASS** for the Weil row contradicts its own C-06 for the oriented functional and is downgraded to OPEN, in agreement with W16-6P2.
7. **Carbon Theorem 3, 25/28 against 3/28: PROVED, with refinements.**
   - The certificates are explicit decompositions and Farkas functionals.
   - The dim-19 outside vector also arises from two $D_{10}$ meeting in a $C_2$. Altogether 5 unordered orbits (240 ordered pairs) lie outside.
   - Each outside vector is a monomial character plus $k\chi_4$, with $k_{\min}=1,2,1$.
   - Carbon's dim-6 list omits $(V_4,S_3)$.
   - Consolidated: the Compositum quotient is entire for 3,241 of the 3,481 ordered pairs.
8. **Carbon Theorem 4, the unified impossibility for $\mathcal C\cup\mathcal C_{\rm bulk}$ and Axioms Z1–Z4: QUALIFY.**
   - The theorem holds component-wise in narrowed scopes. $\mathcal C_{\rm JM\text{-}Ar}$ must exclude pair-incidence markings (response L243–L252).
   - Z2's claimed non-abelian necessity is not proved. For the size problem the wall is a $\mathrm{GL}_1$ zero-free strip for two Hecke $L$-functions over $F_{12}$ (T-3).
   - Z3 and Z4 are design axioms, not theorems.
9. **Calibration Atlas:** 12 of 12 live `--screen` runs return the predicted verdicts, including 5 mutation controls.

## 1. Custody and drift

| Pinned input | Bytes | SHA-256 |
|---|---:|---|
| `attacks/wave-16/web_ui_prompts/prompt_w16_6p2_6pro_cross_prime_coupling_5point_gate.md` | 13,410 | `5be01e914c77b6bebf1cd18f23a89d567b3d7a7e64286f1091161a539999020c` |
| `attacks/wave-16/private-response-archive/prompt_w16_6p2_response.md` | 22,862 | `ce04b4c2b5c7c3da27287863b2856ba5df6738488d9554140990f0f0d1e0f6f9` |
| `attacks/wave-16/carbon_w16_bulk_coupling_5point_gate.md` | 40,301 | `a2628b7bb7ef1c25fffd537c452849155d3f79b77f400895f59f3b578f7b34e9` |
| `attacks/checks/carbon_w16_bulk_coupling_5point_gate_check.py` | 55,933 | `993c9921543448630bacae388f3c07b2053bb0da798bb401722bd83230ff024c` |
| `attacks/wave-16/w16_foundational_attack_plan.md` | 14,137 | `228715f2699d5fd98d63b0a1353fe04b53af70c3f86ed926fd97daf2820b3c63` |
| `calibration/ATLAS.md` | 11,814 | `03b6856288444486fd55b4ab3cf9b0e7f9b2fb296db3544f4a5336fb3e64810d` |
| `tools/check_calibration_atlas.py` | 51,120 | `069afefe69fb98f26032e35434b07ab61d90016700cc56a5144156e4566fd274` |
| `DedekindConjecture.lean` (read-only) | 848 | `80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4` |
| `ArtinHolomorphy.lean` (read-only) | 2,507 | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` |
| `ExtendedRiemannHypothesis.lean` (read-only) | 452 | `babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f` |
| `SharpMordellConjecture.lean` (read-only) | 38,340 | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |

- Carbon's report and checker and the W16-6P2 prompt equal their `6b532b5` blobs. The response has one byte-identical duplicate in its session-output folder.
- The custody stage asserts 28 response line anchors and 9 Carbon line anchors, so every line this report cites is pinned.
- The archive identity at response L30–L34 has 41 members and SHA-256 `fc0957…94a8`. Both match the digest pinned in `PLAN.md` L3 and the 41 `.lean` files in the tree. The TAR itself is not in the repository, so its byte count of 346,624 is not re-checked.
- No file under `statements_only/statements_only/`, `attacks/wave-*/private-response-archive/` or any session ledger was modified. No shell `rm` was used. Scratch files and checkpoints live outside the repository.

## 2. W16-6P2 claim-by-claim verdicts

Line numbers refer to *`prompt_w16_6p2_response.md`* *(private archive)*. Stage names refer to the verifier.

| # | Lines | Claim | Verdict | Evidence |
|---|---|---|---|---|
| W-01 | L30–L41 | Archive identity and anchor use | COMPUTED | Digest and member count match the record. Byte count not checkable (§1). |
| W-02 | L43–L77 | Four-term exact sequence; $\ker=\pi_J$, $\mathrm{coker}=\pi_I+\pi_J-\pi_H-\pi_{H'}$ | PROVED | `a5_lattice`: dimensions agree with exactness on all 3,481 pairs. |
| W-03 | L79 | Integral cokernel torsion-free | PROVED | Graph $H^1$ argument. `integral_torsion`: unit-pivot elimination leaves no non-unit divisor on all 49 incomparable orbits; rank $=\lvert G/H\rvert+\lvert G/H'\rvert-\lvert G/J\rvert$. Comparable pairs are surjective. |
| W-04 | L88–L98 | Permutation-character table | COMPUTED | `a5_lattice`, table equality. |
| W-05 | L102–L111 | 59, 9, 81, 142, 1,770, 3,481, 49, 1,465 | COMPUTED | 20 ordered orbits are swap-fixed and $81=(142+20)/2$. |
| W-06 | L115–L136 | $m_3=m_{3'}=a(I)+a(J)-a(H)-a(H')$; $m_3>0$ iff incomparable | PROVED | Exhaustive over 3,481 pairs. The case-by-case proof lives in the sandbox-hosted report (§8) and is not needed. |
| W-07 | L142–L166 | Sharp pair $(S_3,A_4)$: $I=C_3$, $J=A_5$, dimensions 1, 14, 6 | COMPUTED | Explicit generators recomputed. Image is $1+2\chi_4+\chi_5$. |
| W-08 | L168–L177 | Exactly four pure dim-6 orbits, 30/30/30/20 | COMPUTED | $(S_3,A_4)$ minimizes source (15) and target (20). |
| W-09 | L179–L209 | $\mathrm{Ind}_{D_{10}}\theta=\chi_3+\chi_{3'}=(6,-2,0,1,1)$; zeta identity; entire; scope disclaimer at L209 | PROVED | The $D_{10}$ sign character is among the 17 monomials. Both sides of the zeta identity are $(0,1,1,0,0)$. Hecke gives entirety. |
| W-10 | L215–L224 | $m_{\chi_3}(W)=m_{\chi_{3'}}(W)$ for every rational module | PROVED | Galois conjugation of the decomposition. |
| W-11 | L226–L241 | $Z$ acts by $\pm4\sqrt5$; $\mathrm{tr}(Z\rho_6(g))=20\varepsilon(g)$; $e_\pm$ over $\mathbb Q(\sqrt5)$ | PROVED | `weil_bulk`: exact central characters. $Z$ acts by 0 on $\chi_1,\chi_4,\chi_5$. |
| W-12 | L243–L252 | Two $C_2,C_2$ orbits with identical cokernels whose generator products lie in different classes | PROVED | `monomial_cone`: $ab=(13542)$ and $ab'=(13452)$ lie in different $A_5$ classes and different pair orbits. |
| W-13 | L258–L270 | Vandermonde orientation $\varepsilon_p=v_p/41959$; the $(k/5)$ law | PROVED / COMPUTED | `euler_factors`: exact $\mathbb F_p$ arithmetic. $(k/5)$ checked for $k=2,3,4$ at the 8 five-cycle primes of $P$. At $p=2$, outside the response's odd-prime scope, the verifier lifts Frobenius modulo 4. That is the record's convention at lower precision ([Fable, wave 13](../checks/fable_audit_w13_p01_p06_check.py#L1788-L1815)), and it gives the record's $\varepsilon_2=-1$. |
| W-14 | L272–L302 | Prime table: classes, $\varepsilon_p$, local factors $D_5,D_3,D_2$ | COMPUTED | Local factors recomputed from coset cycle structure. The $5A$ and $5B$ factors coincide. |
| W-15 | L304–L315 | `11a1`: $a_p$, counts, node $(5,5)$, split cone $v^2-3u^2$; $c_4,c_6,\Delta$ | COMPUTED | Eta product and brute-force point counts. Here $a_{11}=a_{121}=1$. |
| W-16 | L317–L326 | $S_P=\log(21115451/2585)$; formula for $B_P$ | COMPUTED | Products over the $\pm$ primes. |
| W-17 | L328 | $a_p$ (or $a_p/\sqrt p$) does not determine $\varepsilon_p$ | PROVED | At 19 and 29, $a_p=0$ while the orientations are 0 and $+1$. |
| W-18 | L336–L343 | Gate matrix | QUALIFY | Gate 1/2 PASS for the $E$-labelled meromorphic architecture is defensible. Gate 3 OPEN is confirmed and is unreachable by meromorphy alone (T-2). Gate 4 OPEN is confirmed. |
| W-19 | L345–L374 | Finite patterns lie in $\mathcal A_{\rm mer}$; the all-positive pattern does not ($c=\sqrt5/5$); $\mathcal A_{\rm mer}$ is not a product set | PROVED | `meromorphy`: exact algebra $c^2=1/5$ and $c_\sigma=(d_+-d_-)\sqrt5/2$. The analytic steps are checked in §3. Hidden inputs: Chebotarev with $o(x)$ error, bounded prime-power terms, a finite factor at 41959, and meromorphy only near $s=1$. |
| W-20 | L376 | First analytic wall OPEN | CONFIRMED | T-2 shows meromorphy cannot supply it. T-3 places it at a $\mathrm{GL}_1$ zero-free strip. |
| W-21 | L378–L386 | Abstract Hecke commutativity does not force cancellation | PROVED | Take $T_p=a_pI$. |
| W-22 | L388–L392 | Totally real, so every lift is even and the weight-one theorem is unavailable | PROVED | `weil_bulk`: Sturm count 5. |
| W-23 | L396–L412 | $F(\zeta_p)\equiv F(1)$; eventual constancy; $F(\zeta_p)=\varepsilon_p$ impossible | PROVED | For exact $\mathbb Z$-valued evaluations; see §4.1 for the base-ring scope. |
| W-24 | L414–L418 | $\mathrm{Res}(\Phi_p,\Phi_r)=\pm1$ allows finite CRT freedom | PROVED / COMPUTED | `habiro` checks six pairs. |
| W-25 | L420 | An intrinsically oriented encoding is OPEN | CONFIRMED | Residue-level decoders exist over a number-field base (§4.1). No estimate is attached. |
| W-26 | L424–L433 | Bézout kills mixed-prime tensor objects | PROVED | Elementary. |
| W-27 | L437–L441 | Gate 4 OPEN | CONFIRMED | Agrees with §4.2. |
| W-28 | L447–L471 | Class $\mathcal C$ and orientation erasure | QUALIFY | Near-definitional: $\mathcal C$ is defined by orientation-invariant primitives. The content lies in the membership lemmas (W-10 and the $J_\pm$ witness). |
| W-29 | L473–L517 | Scaling countermodel with $B\sim\frac4{25}X^2/(\log X)^2$ | PROVED, QUALIFY | The greedy bound $\lvert S_n-T_n\rvert\le\max w$ holds on 919 actual five-cycle primes below 20,000. The countermodel is not in $\mathcal A_{\rm mer}$; T-2 supplies countermodels that are. |
| W-30 | L519–L537 | $d\binom{m+1}{2}=30$; Hermite determinant $2^{16}$ | PROVED / COMPUTED | `carbon_side`. |
| W-31 | L543–L557 | $B_X=\lvert S_X\rvert^2-D_X$, $D_X\sim\frac25X\log X$; domination iff $\delta<\frac12$, or $\delta=\frac12$ with $A\ge\frac12$ | PROVED | `meromorphy`: exponent logic on a grid. |
| W-32 | L14 | No five-gate survivor and no bound for the actual $B_X$ | CONFIRMED OPEN | Nothing here changes it. |
| W-33 | L18–L22, L308, L559 | Sandbox-hosted report, zip and certificates; "21 intentional corruptions" | UNVERIFIABLE | Not in the repository (§8). Every checkable claim was recomputed instead. |

## 3. New results proved in this audit

Notation: $\rho_\sigma(p)$ is the $\chi_3$-local matrix at $p$, with the five-cycle class chosen by $\sigma_p$. The Euler product $L_\sigma$ uses the actual factor at 41959. $P_\sigma(s)=\sum_{p\ \text{five-cycle}}\sigma_p\log p\,p^{-s}$, $F_6$ and $F_{12}$ are the fixed fields of $D_{10}$ and $C_5$, and $\theta$ is the quadratic character of $F_{12}/F_6$.

**T-1 (PROVED; characterization of $\mathcal A_{\rm mer}$).** $\sigma\in\mathcal A_{\rm mer}$ iff $P_\sigma$ continues holomorphically to a neighbourhood of $s=1$. In that case $\mathrm{ord}_{s=1}L_\sigma=0$ and $(s-1)P_\sigma(s)\to0$ as $s\downarrow1$, i.e. the signs are Dirichlet-balanced.

*Proof.*
1. On every class, the chosen trace equals $\tfrac12(\chi_3+\chi_{3'})+\sigma_p\tfrac{\sqrt5}{2}\mathbf 1_{\text{five-cycle}}$. This is checked exactly in $\mathbb Q(\sqrt5)$ by `meromorphy`.
2. Hence $-L_\sigma'/L_\sigma=\tfrac{\sqrt5}{2}P_\sigma+\tfrac12\big(-L'/L\big)(s,\mathrm{Ind}_{D_{10}}\theta)+H_\sigma$. Here $H_\sigma$ collects the prime powers (traces bounded by 3, holomorphic on $\Re s>\tfrac12$) and the finite factor at 41959. The middle term is holomorphic near 1 because $L(s,\theta)$ is entire and $L(1,\theta)\ne0$.
3. ($\Leftarrow$) If $P_\sigma$ is holomorphic on a disc $D\ni1$, then $-L_\sigma'/L_\sigma$ continues to $D$. Since $D\cup\{\Re s>1\}$ is simply connected, $L_\sigma=L_\sigma(2)\exp\int_2^s L_\sigma'/L_\sigma$ continues holomorphically and without zeros to $D$.
4. ($\Rightarrow$) Suppose $L_\sigma=(s-1)^mU$ with $U(1)\neq0$. Then $(s-1)P_\sigma\to-2m/\sqrt5$. Chebotarev and partial summation give $\lvert P_\sigma(s)\rvert\le\sum_{\text{five-cycle}}\log p\,p^{-s}=\frac{2/5+o(1)}{s-1}$, so $\lvert m\rvert\le\sqrt5/5<1$. Hence $m=0$, and $P_\sigma=\tfrac{2}{\sqrt5}(-U'/U-\text{holomorphic})$ is holomorphic. ∎

For the all-positive assignment, $P_+\sim\frac{2/5}{s-1}$, which recovers W16-6P2's exclusion with $\tfrac{\sqrt5}{2}\cdot\tfrac25=\tfrac{\sqrt5}{5}$.

**Corollary (PROVED).** W16-6P2's greedy countermodel (L490–L509) is not in $\mathcal A_{\rm mer}$.

*Proof.* Its partial sums satisfy $S(x)\ge c\,x/\log x$ for large $x$. Then $P_\sigma(s)=s\int S(x)x^{-s-1}dx\ge c'\int^\infty x^{-s}/\log x\,dx-O(1)$. The right side grows like $c'\log\frac1{s-1}$, so $P_\sigma$ is unbounded as $s\downarrow1$. ∎

L517's "need not satisfy the richer meromorphic compatibility" is therefore in fact "does not satisfy". The mechanism, a divergent first-prime series with no meromorphic germ, is the one in the record's sparse-change counterexample ([Astra, wave 3](../wave-03/audit_fable_unified_astra.md#L66-L66)).

**T-2 (PROVED; meromorphy carries no power saving).** Fix $\beta\in(\tfrac12,1)$, $\gamma>0$ and any finite sign prefix. Then some $\sigma\in\mathcal A_{\rm mer}$ extends the prefix and satisfies $B_X\ge c\,X^{2\beta}$ on an unbounded set of $X$. Hence membership in $\mathcal A_{\rm mer}$ implies no bound $O(X^{2-2\delta}(\log X)^{2A})$ with $\delta>0$: take $\beta>\max(\tfrac12,1-\delta)$.

*Proof.*
1. Track the target $F(W)=\kappa W^\beta\cos(\gamma\log W)$ with $\kappa=(\beta^2+\gamma^2)^{-1/2}$ greedily, as at L495–L499. This is the bounded-discrepancy rounding of the record's twin systems ([Fable, wave 3](../wave-03/fable_unified_breakthrough.md#L353-L358)), with an oscillating target near the 1-line in place of critical-line rates. Since $\lvert F'\rvert\le1$, induction gives $\lvert S_n-F(W_n)-C\rvert\le\max_k w_k\ll\log p_n$.
2. Write $g=F'$, so that $g(W)\ll W^{\beta-1}$ and $g'(W)\ll W^{\beta-2}$. Then $P_\sigma(s)=\int g(W(x))x^{-s}\,dW(x)+E_1(s)$. The term $E_1$ collects the second-order Taylor terms and the $O(\log p)$ tracking errors and is holomorphic on $\Re s>0$.
3. Split $dW=\tfrac25dx+dE$ with $\lvert E(x)\rvert\ll x$, and integrate the $dE$ part by parts. Every error term is $\ll\int^\infty x^{\beta-1-\Re s}dx$, holomorphic on $\Re s>\beta$.
4. The main term $\tfrac25\int g(\tfrac25x)x^{-s}dx$ is meromorphic on $\mathbb C$ with poles only at $s=\beta\pm i\gamma$. So $P_\sigma$ is holomorphic on $\Re s>\beta\ni1$, and $\sigma\in\mathcal A_{\rm mer}$ by T-1.
5. Finally $\lvert S\rvert\ge\tfrac{\kappa}{2}W^\beta$ whenever $\lvert\cos(\gamma\log W)\rvert\ge\tfrac12+o(1)$, and $D_X\ll X\log X=o(X^{2\beta})$. ∎

Numerically, `meromorphy` runs the oscillating greedy model with $\beta=0.9$, $\gamma=3$ on the 919 actual five-cycle primes below 20,000. It checks the tracking bound at every step and records 18 sign changes of $S$.

**T-3 (PROVED identity; the analytic wall in $\mathrm{GL}_1$ form).** By Artin formalism, $\mathrm{Ind}_{C_5}\xi_1=\chi_3+\chi_4+\chi_5$ and $\mathrm{Ind}_{C_5}\xi_2=\chi_{3'}+\chi_4+\chi_5$ (`weil_bulk`; Carbon L76). Hence $L(s,\chi_3)/L(s,\chi_{3'})=L(s,\xi_1,F_{12})/L(s,\xi_2,F_{12})$ exactly. The ramified factors at 41959 agree, because the decomposition group lies in $N(C_3)\simeq S_3$, which contains no five-cycle. With the record's series $D(s)$ ([Fable, wave 6](../wave-06/alpoge_post_reread_fable.md#L208-L221)) and $\chi_3-\chi_{3'}=\sqrt5(\mathbf 1_{5A}-\mathbf 1_{5B})$:
$$\sqrt5\,D(s)=-\frac{L'}{L}(s,\xi_1)+\frac{L'}{L}(s,\xi_2).$$
W16-6P2's first analytic wall (L376) therefore follows from a zero-free strip $\Re s>1-\delta$ for the two entire $\mathrm{GL}_1$ Hecke $L$-functions $L(s,\xi_1)L(s,\xi_2)$ over the degree-12 field $F_{12}$. Under GRH for those two functions, $S_X=O(X^{1/2}\log^2X)$. The wall is open but abelian. This bears directly on Carbon's Axiom Z2 (§4.4).

## 4. Carbon Attack #1: the four load-bearing theorems

Line numbers refer to [`carbon_w16_bulk_coupling_5point_gate.md`](carbon_w16_bulk_coupling_5point_gate.md#L1-L3).

### 4.1 Theorem 1: Habiro orientation kill (C-02, C-03; L15, L31–L32, L54–L63). **QUALIFY**

- **PROVED.** The constant-at-1 collapse $F(\zeta_p)\equiv F(1)\pmod{1-\zeta_p}$ (L59–L60) is the same argument as response L398–L400.
- **PROVED / COMPUTED.** Bridge resultants and their inputs (L55–L57):
  - $\mathrm{Res}(\Phi_p,\Phi_\ell)=\pm1$.
  - $\mathrm{Res}(\Phi_p,\Phi_{p\ell})=\ell^{p-1}$ and $\mathrm{Res}(\Phi_\ell,\Phi_{p\ell})=p^{\ell-1}$, checked on $(2,3)$, $(3,5)$, $(5,7)$, $(5,11)$, $(7,11)$.
  - $(q)_{p-1}(\zeta_p)=p$ for $3\le p\le13$.
- **PROVED.** CRT gives $F(1)\equiv274\equiv-111\pmod{385}$ and the product divergence (L61). The rank of $\mathbb Z[q]/((q)_N)$ is $\sum\varphi(d)\lfloor N/d\rfloor=\binom{N+1}{2}$, checked for $N\le60$ (L63).
- **NIT (L61).** "The first $m$ integer Taylor coefficients" fix $F(\zeta_p)$ modulo $\mathfrak p^{m+1}$. That takes $c_0,\dots,c_m$, i.e. $m+1$ coefficients. With $c_0,\dots,c_{m-1}$ the value is fixed only modulo $\mathfrak p^m$, and exactly so: `habiro` exhibits 27 norm-valuation witnesses with $p\nmid c_m$.
- **REFUTED as stated (L62).** The claim is that "`11a1`'s newform … maps identically to $0\in\widehat{\mathbb Z[q]}$".
  - No ring map $\mathbb Z[[q]]\to\widehat{\mathbb Z[q]}$ extends the identity on $\mathbb Z[q]$. Indeed $1-q$ is a unit in $\mathbb Z[[q]]$, but evaluation at $q=1$ sends it to 0 in $\widehat{\mathbb Z[q]}$.
  - The product truncations do tend to 0, since they lie in $((q)_M)$ for $N\ge M$. The truncations of the unit $(q;q)_\infty$ (constant term 1) tend to 0 as well.
  - The partial sums of the same $q$-expansion have no Habiro limit. Their values at $q=1$, $\sum_{n\le N}a_n$, move at every $N=11^k$ because $a_{11^k}=1$.
  - So the "image" belongs to the approximation scheme, not to `11a1`. Carbon's Gate-5 FAIL for Habiro (L44) survives on its other leg.
- **QUALIFY (scope of the kill).** The obstruction concerns $\mathbb Z$-valued readouts.
  - In $R=\mathbb Z[T]/(h)$ the constant $T$ reduces at each five-cycle prime to a root in $\mathbb F_{p^5}$. Its Frobenius-ordered Vandermonde equals $\varepsilon_p\cdot41959\bmod p$, whatever the starting root. `habiro` checks all 16 five-cycle primes $3\le p<200$.
  - This is the residue-Frobenius gluing of the record's relative Habiro model (*Sol, local Habiro* *(private archive)*).
  - The orientation then comes from the base ring, not from Habiro structure. Carbon's kill is a theorem about the base $\mathbb Z$, and W16-6P2 is right to keep L420 OPEN.

### 4.2 Theorem 2: Weil archimedean bulk cancellation (C-06; L18, L35, L73–L80). **PROVED, with a gate correction**

- **PROVED.**
  - The Sturm count is 5, with roots $\approx-2.9230,-1.5824,-0.1966,0.6536,5.0484$.
  - $\mathrm{Ind}_{C_5}\xi_{1,2}$ are as stated, so $\mathrm{Ind}(\xi_1-\xi_2)=\chi_3-\chi_{3'}$.
  - $\dim V_3^H=\dim V_{3'}^H$ on all 59 subgroups.
  - Both gamma factors are $\Gamma_{\mathbb R}(s)^3$.
  - At 41959, $h\equiv(T-a)(T-b)(T-c)^3$. The index of $\mathbb Z[\alpha]$ is 1, since otherwise $\lvert d_K\rvert=1$, contradicting Minkowski. So inertia is $C_3$ and tame, and the conductor exponent is 2 for both characters.
  - The decomposition group lies in $N(C_3)\simeq S_3$, so the ramified factors agree. $W_\infty$ and $\log\mathfrak f$ therefore cancel identically, as claimed at L79.
  - This is elementary: $\chi_3$ and $\chi_{3'}$ agree off the five-cycles. The equality of fixed-space dimensions is already in the record (same Fable passage as T-3).
- **QUALIFY (gate bookkeeping, L47).** The Weil row awards **Gate 4 PASS** because "$\Gamma_{\mathbb R}(s)$ replaces compact geometric $\mathbb P^1_{\mathbb F_q}$".
  - Gate 4 ([plan](w16_foundational_attack_plan.md#L31-L38)) requires a proof that the $\mathbb Z$ mechanism relies on archimedean or characteristic-zero structure.
  - By C-06 the archimedean factors contribute exactly zero to the oriented functional. The PASS rests on an ingredient Carbon itself proves inert, so it is downgraded to OPEN, as in response L437–L441.
- **CONFIRMED beyond Carbon's checker (L80).** The $S_5$ parenthetical holds:
  - $S_5$ has 156 subgroups, 515 pairs $(H,\xi)$ and 43 distinct monomial characters.
  - Both $\mathbf 1-\chi_4+\chi_6$ and $\mathrm{sgn}-\chi_{4'}+\chi_6$ pass all 43 tests.
  - Carbon's checker counts the subgroups and monomials but never tests the two survivors.

### 4.3 Theorem 3: the $A_5$ 25/28 against 3/28 dichotomy (C-07; L20, L36, L88–L97). **PROVED, with refinements**

- **PROVED.** $m_1=0$ and $m_3=m_{3'}$ hold on all 3,481 pairs, which give 28 distinct vectors, 27 of them nonzero.
- **PROVED (inside).** The 25 inside vectors have explicit $\mathbb Z_{\ge0}$ decompositions into the 17 monomial characters, using at most 6 generators. Every target has $m_1=0$, so only inductions of nontrivial characters occur. The 25 $L$-functions are therefore products of entire Hecke $L$-functions.
- **PROVED (outside).** The functionals $y_1=(1,1,1,-1,0)$ and $y_2=(2,1,1,-2,1)$ are nonnegative on all 17 monomials and negative on the three outside vectors. They are Carbon's inequalities $m_4\le2m_3$ and $2m_4-2m_3\le m_5$ (L95). Carbon's checker hand-codes them; this audit certifies them as Farkas functionals. $y_1$ is the record's CP-064 witness $(1,1,1,-1,0)$.
- **QUALIFY (witnesses, L96).** The dim-19 vector $(0,1,1,2,1)$ is also the cokernel of two $D_{10}$ meeting in a $C_2$ (join $A_5$). It occupies 3 unordered orbits: two of type $(C_2,C_5)$ and one of type $(D_{10},D_{10}')$, 150 ordered pairs in all. Altogether the outside vectors fill 5 unordered orbits and 240 ordered pairs.
- **Refinement.** Each outside vector is a monomial-cone element plus $k\chi_4$, with minimal $k=1,2,1$. Minimality is certified by Farkas functionals from a bounded integer search. Since $\chi_4=\pi_{A_4}-1$, we have $L(s,\chi_4)=\zeta_{K_h}/\zeta$. Entirety of the three outside quotients therefore follows from `DedekindConjecture.Quotient` for $(\mathbb Q,K_h)$. This is an implication, not the equivalence that "reducing directly" (L97) suggests.
- **QUALIFY (minimal carriers, L94).** Carbon lists $(S_3,A_4)$ and $(C_2,C_2')$. It omits $(V_4,S_3)$ (30 pairs) and does not separate the two relative positions of $C_2,C_2$. Response L168–L175 is complete.
- **Consolidated.** The Compositum quotient for $(L_h^H,L_h^{H'})$ is entire unconditionally for 3,241 of the 3,481 ordered pairs. The other 240 reduce to `Quotient` for $K_h$.
- **Reconciliation with W16-6P2.** The 3,481 ordered pairs fall into 142 ordered orbits, 20 of them swap-fixed, and hence 81 unordered orbits. The 32 comparable unordered orbits give the zero vector, and the 49 incomparable orbits give the 27 nonzero vectors.

### 4.4 Theorem 4: unified class impossibility and Axioms Z1–Z4 (C-09; L119–L134). **QUALIFY**

- **Component scope.**
  - $\mathcal C_{\rm Hab}$ holds for $\mathbb Z$-valued readouts (§4.1).
  - $\mathcal C_{\rm JM\text{-}Ar}$ holds for character and isomorphism-class outputs and for per-subgroup local completions. Its Gate-2 kill does not extend to "rational $\mathbb Q[G]$-module functors" that keep pair-incidence data. Response L243–L252 (recomputed) gives two $C_2,C_2$ orbits with equal cokernels whose generator products lie in $5A$ and $5B$, so a functor of the diagram $G/H\leftarrow G/I\to G/H'$ that remembers the orbit separates them. The class needs the explicit exclusion that W16-6P2's $\mathcal C$ makes at L454.
  - $\mathcal C_{\rm W\text{-}Arch}$ holds (§4.2).
  - $\mathcal C_{\rm Ghost\text{-}VLin}$: the numbers reproduce. Bit sizes are 6,836, 25,074 and 31,927, the trace is positive, $\mathcal V_5\bmod7=2+6T+5T^2+5T^3$ and $\mathcal V_7\bmod5=3T+T^2+T^3$.
- **Z1.** The proved content is $I_1^{\otimes8}\subsetneq I_8$ on the fixture. The "must" is a design requirement.
- **Z2: not proved, and mislocated for the size problem.**
  - $W_\infty\equiv0$ and $\psi_4=-\chi_3+\chi_{3'}+\chi_4$ show only that two specific abelian routes fail. $\psi_4$ passes all 17 tests and is the record's stress character $\Theta$ ([Fable, wave 6](../wave-06/alpoge_post_reread_fable.md#L213-L215)).
  - By T-3, the plan's quadratic size problem needs a zero-free strip for two $\mathrm{GL}_1$ Hecke $L$-functions, which is abelian.
  - Non-abelian input is needed for entirety of $L(s,\chi_3)$ itself, which is the separate `ArtinHolomorphy` wall.
  - W16-6P2's $\mathcal A_{\rm mer}$ constraint uses only Brauer meromorphy and Chebotarev.
- **Z3.** Only "valuation-linear implies zero net balance" is proved. Necessity of the particular `HasUnitMass` $L^{2/m}$ channel is not.
- **Z4.** It has no checkable mathematical content.
- **Loopholes outside $\mathcal C\cup\mathcal C_{\rm bulk}$:**
  - global analytic constraints of $\mathcal A_{\rm mer}$ type, which pass Gates 1/2 but not Gate 3 by meromorphy alone (T-2);
  - pair-incidence and mixed-word data;
  - Habiro rings over a number-field base.

## 5. Convergence and divergence: W16-6P2 against Carbon

| Topic | W16-6P2 | Carbon | Status after audit |
|---|---|---|---|
| Join–meet exact sequence | L43–L77, map $u-v$ | L89–L91, map $u+v$ | Converge (sign convention only) |
| Orbit and vector census | 81 / 142 / 49 / 1,465 (L102–L111) | 28 vectors on 3,481 pairs (L92) | Converge; reconciled in §4.3 |
| Integral torsion-freeness | PROVED (L79) | absent | W16-6P2 only; verified |
| Rational blindness $m_3=m_{3'}$ | L215–L224 | L92 | Converge |
| Orientation in pair incidence | Refutes "every readout blind" (L243–L252) | "never split" (L92); $\mathcal C_{\rm JM\text{-}Ar}$ (L123) | Diverge in scope; W16-6P2 correct, Carbon must narrow |
| Minimal dim-6 carriers | four orbits (L168–L175) | two types (L94) | Carbon incomplete |
| $\mathrm{Ind}_{D_{10}}\theta$ entire | L179–L209 | L94 | Converge |
| Monomial cone 25/3 | absent | L95–L97 | Carbon only; verified and refined |
| Habiro collapse | L398–L412 | L59–L61 | Converge |
| Habiro gate verdicts | Gate 1 PASS, 2–5 OPEN (L340) | Gate 1 PASS, 2–5 FAIL (L44) | Reconciled: Carbon's FAILs hold over $\mathbb Z$, W16-6P2's OPEN for encodings of $h$ |
| `11a1` | $a_p$ does not determine $\varepsilon_p$ (L328) | "↦ 0" (L62) | Carbon claim REFUTED as stated |
| Automorphic route | even, weight one unavailable (L388–L392) | even, circular with Artin (L17, L71) | Converge |
| Explicit formula, Gate 2 | $E$-labelled meromorphic bulk PASS (L338) | archimedean bulk FAIL (L47) | Converge after scoping: orientation lives in finite factors and zeros |
| Gate 4 | OPEN (L437–L441) | Weil PASS (L47) | Diverge; Carbon's PASS contradicts its C-06, downgraded to OPEN |
| Meromorphic global constraint | $\mathcal A_{\rm mer}$ (L345–L374) | absent | W16-6P2 only; PROVED; T-1 and T-2 |
| Class impossibility | $\mathcal C$ with scaling countermodel (L445–L537) | $\mathcal C_{\rm bulk}$ (L121–L127) | Complementary; the union holds in narrowed scopes |
| Metric blindness $J_\pm$ | L462–L468 | L67 | Converge |
| Jets and Hermite | L519–L535 | C-03, SI-06 | Converge |
| Location of the analytic wall | divisor of $L_3/L_{3'}$ (L376) | non-abelian converse (Z2, L132) | Diverge; T-3 sides with W16-6P2 |

## 6. Live Calibration Atlas `--screen` runs

All 12 specs use the 13-key, 15-line schema except the INVALID control. They run in parallel inside `tempfile.TemporaryDirectory()` through `uv run --offline --with sympy python3 -B tools/check_calibration_atlas.py --screen`. `NOT_YET_REFUTED` means only that a spec survives the negative pre-filter.

| Spec id (`opus-w16p2-…`) | Encodes | Verdict | Codes | Exit |
|---|---|---|---|---:|
| `g1-meromorphic-divisor-tail` | Gate-1 meromorphic constraint, qualitative | NOT_YET_REFUTED | none | 0 |
| `g3-pole-free-strip-unconditional` | $m^2\cdot h_{\rm strip}$ gain without a declared bound | CONDITIONAL_ON_LOWER_BOUND | UNPROVED_LOWER_BOUND_SMUGGLED | 0 |
| `g3-pole-free-strip-declared` | same, declaring `hstrip > d/2` | NOT_YET_REFUTED | none | 0 |
| `g5-class-c-valuation-linear` | class $\mathcal C$, valuation-linear, gain $m^2$ | KILLED | CONSERVATION_COLLAPSE | 1 |
| `g5-class-c-nonlinear-repack` | class $\mathcal C$, nonlinear repackaging (Atlas leaves it to Lane C) | NOT_YET_REFUTED | none | 0 |
| `habiro-finite-crt-gain` | finite CRT gain $m$ against $d\binom{m+1}{2}$ | KILLED | CONSERVATION_COLLAPSE | 1 |
| `abstract-hecke-commutation` | $m^2\cdot$hecke without a bound | CONDITIONAL_ON_LOWER_BOUND | UNPROVED_LOWER_BOUND_SMUGGLED | 0 |
| `mutant-kodaira-slope` | wild slope $3/4$ in place of $7/8$ | KILLED | WILD_SLOPE_MISMATCH | 1 |
| `mutant-cm-trap-gain` | positive gain on `cm_E0xE0` | KILLED | FALSE_POSITIVE_ON_TRAP | 1 |
| `mutant-entry-sum` | $\mathrm{GL}_2(\mathbb Z)$ invariant $a+b+c+d$ | KILLED | BASIS_DEPENDENT | 1 |
| `mutant-f3-offset` | `11a1` $X_{1583}$ offset interval $[-0.96,-0.90]$ | KILLED | FALSE_POSITIVE_ON_TRAP | 1 |
| `mutant-extra-key` | a 14th key, `orientation` | INVALID | none | 2 |

## Escalation Lists (For Targeted Fable / Carbon Spot-Checks)

### List A: technical uncertainties

- **A-1 · Literature status of the $A_5$ quintic Dedekind quotient.**
  - Carbon (L97) and the record ([Fable, wave 6](../wave-06/alpoge_post_reread_fable.md#L208-L221)) treat entirety of $\zeta_{K_h}/\zeta$ for the totally real $A_5$ quintic $K_h=\mathbb Q[T]/(h)$ as open (`DedekindConjecture.Quotient`).
  - §4.3 proves that the three outside vectors reduce to it, with $k_{\min}=1,2,1$.
  - Check: is entirety of $\zeta_K/\zeta$ known for $A_5$ quintics, and does the answer depend on parity? If known, Carbon's 3/28 OPEN becomes PROVED and Compositum holds for all 3,481 pairs.
- **A-2 · Analytic details of T-2 (this report, L115–L124).**
  - Check that $P_\sigma$ for the oscillating greedy target is holomorphic on $\Re s>\beta$ using only $W(x)\asymp x$.
  - Recheck three steps: the split $dW=\tfrac25dx+dE$, the vanishing of the boundary terms for $\Re s>\beta$, and the second-order Taylor term $\sum F''(\xi_n)w_n^2p_n^{-s}$. The record's audit of the twin systems treats the same rounding remainder ([Astra, wave 3](../wave-03/audit_fable_unified_astra.md#L30-L30)).
- **A-3 · Converse direction of T-1 (this report, L99–L105).**
  - Confirm that holomorphy of $P_\sigma$ on a disc $D\ni1$ continues $L_\sigma$ holomorphically and without zeros to $D$. The argument needs $D\cup\{\Re s>1\}$ simply connected and $\tfrac12(-L'/L)(s,\mathrm{Ind}_{D_{10}}\theta)$ holomorphic near 1, i.e. $L(1,\theta)\ne0$.
  - Check also the $\Rightarrow$ bound $\lvert m\rvert\le\sqrt5/5$.
- **A-4 · Does T-2 survive meromorphy on a half-plane?**
  - T-2 needs meromorphy only near $s=1$. After a finite prefix the amplitude and phase of the target are free, so the residues of $P_\sigma$ at $\beta\pm i\gamma$ can be set to $-2m/\sqrt5$ with $m\in\mathbb Z_{>0}$. That plants zeros of order $m$ in $L_\sigma$. This is a sketch, not proved here.
  - Under GRH for $\zeta_{L_h}$ the Chebotarev error is $O(x^{1/2}\log x)$, and $L(s,\theta)$ has no zeros on $\Re s>\tfrac12$. The error terms should then continue to $\Re s>\tfrac12$, making $L_\sigma$ meromorphic there while $B_X=\Omega(X^{2\beta})$.
  - Check the continuation of the $dE$ terms and the residue bookkeeping. If the sketch holds, only zero-free input can supply Gate 3, as T-3 suggests.
- **A-5 · Habiro jets for genuine completions.**
  - The jet law and its off-by-one (Carbon L61) were checked only on polynomial representatives $\sum_{n<7}a_n(q)(q)_n$ ([verifier](../checks/opus_audit_w16_6p2_and_carbon_crosscheck.py#L951-L1043)).
  - Check the extension to infinite Habiro series: continuity of $\widehat{\mathbb Z[q]}\to\mathbb Z[\zeta_p]^\wedge$ and convergence of the Taylor expansion at $\zeta_p$.
- **A-6 · Carbon's other Gate-4 PASS rows.**
  - Arakelov (L45: "Green's currents replace missing ∞ curve fibre") and Hecke (L46: "Lafforgue over $\mathbb F_q(t)$ vs Maass analytic wall") were not adjudicated here.
  - Test each against the plan's Gate-4 disjunction ([plan](w16_foundational_attack_plan.md#L31-L38)) as was done for the Weil row in §4.2.
- **A-7 · Exact relative Habiro sections.**
  - §4.1's decoder is a residue-level statement.
  - Check whether the record's relative order $\mathcal W_p(C)$ (*Sol* *(private archive)*) has global sections whose $\zeta_p$-values equal $\varepsilon_p$ exactly, or whether its residue-Frobenius gluing forces a collapse like $F(\zeta_p)\equiv F(1)$.

### List B: high-impact load-bearing claims

- **B-1 · Irrational pole-order meromorphy constraint (response L10, L345–L374). Verdict: PROVED.**
  - The all-positive assignment is not meromorphic at $s=1$ because $c=\sqrt5/5\notin\mathbb Z$.
  - This carries W16-6P2's Gate-1/2 PASS.
  - It is sharpened by T-1 ($\mathcal A_{\rm mer}$ iff $P_\sigma$ is holomorphic near 1) and bounded by T-2 (no power saving).
  - Surgical Fable 5.2 check: T-1 and T-2, which are now the load-bearing statements.
- **B-2 · Integral torsion-freeness (response L79). Verdict: PROVED.**
  - Proved by graph $H^1$ and by unit-pivot elimination on all 49 incomparable orbits, with planted torsion detected ([verifier](../checks/opus_audit_w16_6p2_and_carbon_crosscheck.py#L460-L570)).
  - Integral Compositum cokernels and any later Lean formalization depend on it.
  - Check: an independent Smith normal form of the 60 × 60 cases.
- **B-3 · Disagreement: "`11a1` ↦ 0 ∈ $\widehat{\mathbb Z[q]}$" (Carbon L62, C-03 at L32). This audit: REFUTED as stated.**
  - The statement is ill-posed and the zero is a truncation artifact.
  - Fable third check: is there any natural completion or ring map under which it is meaningful?
- **B-4 · Disagreement: Carbon's Weil Gate-4 PASS (L47) against its own C-06 (L35, L79). This audit: OPEN.**
  - Fable third check: can any reading of Gate 4 credit a mechanism whose archimedean part cancels identically on the oriented functional?
- **B-5 · Disagreement: Carbon Axiom Z2 (L132) against T-3. This audit: Z2 mislocates the size wall.**
  - Fable third check: verify $L(s,\chi_3)/L(s,\chi_{3'})=L(s,\xi_1)/L(s,\xi_2)$ over $F_{12}$, including the ramified factor at 41959.
  - Then check the consequence that the size wall is a $\mathrm{GL}_1$ zero-free strip.
- **B-6 · Disagreement: scope of Carbon Theorem 5.1 for $\mathcal C_{\rm JM\text{-}Ar}$ (L123, L127) against response L243–L252. This audit: QUALIFY.**
  - The theorem needs an explicit exclusion of pair-incidence markings.
  - Fable third check: do "rational $\mathbb Q[G]$-module functors" include diagram data that separates the two $C_2,C_2$ orbits?
- **B-7 · Carbon's 25/28 entire and 3/28 OPEN (L20, L36, L95–L97). Verdict: PROVED, with refinements.**
  - The certificates are explicit decompositions and Farkas functionals. The refinements are the second dim-19 witness and the values of $k_{\min}$.
  - This settles `SI-05`'s Lane-C join–meet test.
  - The OPEN status of the 3/28 depends on A-1.
- **B-8 · W16-6P2's class-$\mathcal C$ Gate-5 credit (L12, L445–L537). Verdict: QUALIFY.**
  - Orientation erasure is near-definitional.
  - The credit should rest on the scaling countermodel and T-2.
  - Fable third check: does a definitional invariance theorem satisfy the plan's demand for a "formal impossibility theorem against a named class" ([plan](w16_foundational_attack_plan.md#L31-L38))?

## 7. Scope limitations and surviving open axioms for a theory of $\mathbb Z$

**Out of scope.** This audit makes no claim about the truth of `ArtinHolomorphy`, `ExtendedRiemannHypothesis` or `DedekindConjecture`, and produces no Lean formalization. It does not re-check the following Carbon items:
- the Arakelov and Swan data ($3/4$ against $7/8$);
- the 151 Hecke commutation pairs;
- $M_2\ge2.70955$;
- the Atlas specs in Carbon's own table.

**Open after the audit.**
- O-1: a zero-free strip for $L(s,\xi_1)L(s,\xi_2)$ over $F_{12}$, or a pole-free strip for $D(s)$ (W16-6P2's wall in $\mathrm{GL}_1$ form).
- O-2: entirety of $L(s,\chi_3)$ for the even icosahedral field.
- O-3: `Quotient` for $K_h$, which covers the 240 outside pairs.
- O-4: Gate 4 for every architecture.
- O-5: a positivity link to `Disc` and `dlog` (Gate 5's first branch).

**Surviving axioms, in audited form.**
- Z1′ (proved at fixture level): local integrality is a graded, non-multiplicative filtration, $I_1^{\otimes8}\subsetneq I_8$.
- Z2′ (relocated): an oriented analytic input controlling the divisor of $L(s,\xi_1)/L(s,\xi_2)$. This is abelian at the level of size estimates; non-abelian input is needed only for entirety of $L(s,\chi_3)$ itself.
- Z3′: a positivity channel beyond product-formula conservation. Necessity of the specific `HasUnitMass` form is unproved.
- Z4: heuristic.

**New constraint from T-2.** No theory whose only global analytic input is meromorphy near $s=1$ can produce a power-saving bound for $B_X$.

## 8. Sandbox-hosted artifacts that cannot be verified

W16-6P2 L18–L22 and L308 cite material that exists only at sandbox-hosted links and is not in the repository:
- `W16-6P2_report.md`, with its 81 rows, 59 generator descriptions and 142 representatives;
- `W16-6P2_verification.zip`, with its verifier, JSON and CSV certificates, manifest and TAR copy;
- `W16-6P2_verification.txt`;
- the "21 intentional corruptions";
- the "every modular factorization and coefficient certificate" of L308.

None of these were used. Every checkable mathematical statement they support was recomputed independently (§2). The case-by-case proof behind W-06 is replaced by exhaustive computation.

## 9. Verifier, timings and privacy

| Stage | Time (ms) | Stage | Time (ms) |
|---|---:|---|---:|
| `custody` | 0.5 | `habiro` | 902.2 |
| `a5_lattice` | 70.6 | `weil_bulk` | 4.7 |
| `integral_torsion` | 3.2 | `monomial_cone` | 28.0 |
| `euler_factors` | 39.2 | `carbon_side` | 69.6 |
| `meromorphy` | 295.8 | `atlas_screens` | 392.6 |

- **Runs.** `uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w16_6p2_and_carbon_crosscheck.py`. Options: `--stage`, `--checkpoint`, `--resume`, `--selftest`. Every stage runs under `signal.alarm(15)`. The overall facts digest is `619f5faeb12efd75`.
- **Selftest (16/16).** It includes:
  - 11 targeted mutants, each required to fail at the invariant it targets (custody, lattice counts, discriminant, residue, CRT, induction, cone split, ghost bits, Atlas expectation and privacy);
  - planted-torsion controls;
  - a checkpoint write and resume round trip, a forced rerun on a changed input digest, and fallback from a corrupt checkpoint.
- **Privacy.** At freeze the brief's `grep -rnEi` command finds 0 hits on the verifier and on this report. The inbox entry is linted for the same tokens before submission. Afterwards the verifier's `privacy` stage scans all three with its split-token pattern.

## 10. Novelty ledger

- **New in this audit.** T-1, T-2, the corollary excluding the greedy countermodel, and the consequence of T-3 for Z2. T-2 and the corollary reuse devices from the record (last item below); what is new is their use on $\mathcal A_{\rm mer}$. Also:
  - the second dim-19 witness $(D_{10},D_{10}')$;
  - $k_{\min}=1,2,1$;
  - the omission of $(V_4,S_3)$ from Carbon's list;
  - the truncation artifact behind "`11a1` ↦ 0";
  - verification of the $S_5$ survivors;
  - the inconsistency of Carbon's Weil Gate-4 PASS;
  - the 3,241-of-3,481 Compositum consolidation.
- **First stated in W16-6P2** (as far as greps for the object names show):
  - the irrational pole order and the non-product structure of $\mathcal A_{\rm mer}$;
  - integral torsion-freeness;
  - the four pure orbits and the $(S_3,A_4)$ Compositum instance;
  - the relative-position refutation;
  - the scaling countermodel;
  - the diagonal threshold.
- **Already in the record.**
  - 59 / 159 / 17 ([W6-07](../wave-06/webui_audit_w6_05_07_carbon.md#L161-L165)), and $\psi_4=\Theta$ with the witness $(1,1,1,-1,0)$ ([Fable, wave 6](../wave-06/alpoge_post_reread_fable.md#L213-L215));
  - $D(s)$, equal fixed-space dimensions and the reduction to $\zeta_{F_5}/\zeta$ ([Fable, wave 6](../wave-06/alpoge_post_reread_fable.md#L208-L221));
  - the Brauer identity for $\chi_3$ through $\mathrm{Ind}_{C_5}\lambda$ ([W10-03/04 check](../checks/webui_audit_w10_03_04_carbon_check.py#L721-L721));
  - the relative Habiro model (*Sol* *(private archive)*);
  - the oriented census below 20,000 with $\varepsilon_2=-1$ ([Fable, wave 13](../checks/fable_audit_w13_p01_p06_check.py#L1788-L1815)), $J_\pm$, the jet colength and the Hermite determinant $2^{16}$;
  - the bounded-discrepancy rounding behind T-2 and the log-divergence mechanism behind the corollary (wiki B62; [Fable, wave 3](../wave-03/fable_unified_breakthrough.md#L342-L361) and [Astra, wave 3](../wave-03/audit_fable_unified_astra.md#L62-L66)).
