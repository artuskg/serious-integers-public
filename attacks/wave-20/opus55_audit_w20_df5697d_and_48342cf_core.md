# Opus 5.5 cross-family Dual-List audit of `df5697d` (Lane 4 R1) and the `48342cf` external-mining core

Wave 20 · Stage B · 12 December 2026 · audited pin `e8b7df3` · [standalone verifier](../checks/opus55_audit_w20_df5697d_and_48342cf_core_check.py) · [Gate C ledger](../../STRENGTH_LEDGER.md#L12-L23)

## Decision

- **B486 ruling: the C22 qualification is discharged, so C22 and C29 become VERIFIED at paper level.**
  - Fable's audit kept both at QUALIFIED for exactly two reasons ([594a818 §3.6](fable52_bedrock_audit_284fe84_bmy_all_eps_abc_and_census.md#L204)):
    - the archive predicates had been bound to stable models and $H^0(\omega^{\otimes m})$ only in an earlier wave, and Fable did not re-prove that binding;
    - the uniform lower mass bound and the integer $J$ were existence arguments by compactness.
  - `df5697d` §1 removes both reasons:
    - §1.1 writes out the binding, and I re-checked it against the archive definitions.
    - The two-Gauss sandwich (2) replaces $J$. It is explicit at every finite place, including 2 and 3.
    - §1.3 replaces compactness by explicit two-sided mass bounds.
  - Every condition that the post-pin blueprint `39aef84` attached to this promotion passes.
  - **Effect.** B486 becomes a verified paper implication: literal genus-two BMY implies (3) for every absolute degree cap and every slack, with a free (existential) intercept.
  - **Limits.** Nothing becomes unconditional. BMY stays open, the intercept has no executable modulus, there is no Lean, and Gate C stays 0/6.
- **No audited claim is REFUTED.** Of 48 itemized claims, 44 are VERIFIED and 4 QUALIFIED:
  - `df5697d`: 27 / 3 / 0;
  - `48342cf`: 17 / 1 / 0.
  - Section 4 lists five errata and two nits; none changes a verdict.
- **The archimedean claims of §1.3 hold, with wide margins.** On 149 integrals the normalized ratios $A/V$, $B/(UV)$ and $C/V$ lie in $[4.20,20.43]$, where the claim allows a factor $2^{24}$. The log ratio lies in $[2.99,4.86]$, against $48L$.
  - The growth rates come out at exactly $4\pi/3$, both as $|a|\to0$ and as $a\to1$.
  - The uncorrected term grows from 5.92 at $|a|=1/8$ to 10.81 at $|a|=10^{-250}$. This confirms that an $O(1)$ identification with Weil height is false. Note that no upstream source had asserted one (E1).
- **The zero-BMY bridges are VERIFIED.**
  - Sharp Mordell implies (3) by the direct `LineHeightWith` path, and Height implies (3) through the explicit line (5).
  - Both then give the all-$(6+\epsilon)$ sharp Szpiro bound of §2.4.
  - `K_qual` stays 21 and `K_exact` stays 28.
  - The stronger statement that the *unmarked* $C_*$ clause alone suffices goes through the transfer (6) of §2.3, which is a sketch. It is QUALIFIED.
- **The unconditional signed result (12) is VERIFIED.**
  - At $\theta=1/64$, outside $O_\epsilon(X^{63/64+\epsilon})$ primes, both first branches satisfy $\log\lambda_8(u_2)/8\le-\tfrac{4933}{4096}\log X+O(1)$ and $\log\lambda_{16}(u_3)/16\le-\tfrac{525}{16384}\log X+O(1)$.
  - The constants $13125/4096$ and $66061/16384$ and the 64-prime certificates were recomputed.
- **All audited `48342cf` claims hold.**
  - These were already audited after the pin: within the family by `f2965f2` (TRANSFER, FIBRES, SUPPORT, Brox, Dexter), and for GRID and DIAGONAL by `716421e` and Carbon's `a772e29`. This audit is the cross-family confirmation. Its verifier imports nothing from the audited checkers.
  - Two GRID statements carry limits. The off-line limit is QUALIFIED, and the $O(T\log\log(10+T))$ frequency count holds at fixed $m$ (E3).
- **Gate C: 0/6.**

## 0. Custody, scope and HEAD drift

**Pins.** The brief requires a checkout at or after `e8b7df3` (`e8b7df3a44112b8b34cce9a6c4d210ca5c19bac0`), the merge of `df5697d` and `48342cf`. The verifier checks 21 digests and the statements archive, both in the checkout and in the synced tree on the compute host. All of them equal their pinned blobs:

| Input | SHA-256 |
|---|---|
| *statements archive* *(private archive)* (41 Lean members) | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| [`df5697d` report](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md) | `2da93eb7397fbf59bfd2885bbfa6823dd3dcde8f22650b9c01ba7dd683f18107` |
| [`df5697d` checker](../checks/astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom_check.py) | `be6b5c7b2cdd5982e2cadd10a9df4ca757759cc7f5ad188534a76b30e04da4ef` |
| *`df5697d` inbox entry* *(private archive)* | `06ca7500484e62b73d9a1bcb15e5cbd371929e9918abf3191b2ae4d7c51b45bf` |
| *TRANSFER* *(private archive)* | `f9122fd1719437e51c9512cd2c52790d86f620c35f6ece3a04f152e517b7df08` |
| *FIBRES* *(private archive)* | `17446fe38d6c9eecf6fbe5a0029c8356a8e6442350b7b29a36d48e86968a666a` |
| *SUPPORT* *(private archive)* | `3a4dd22928facfdd1399bcd4fbc3f1a4cab6a9bed31b55a2a8ffc4ca6d390c0f` |
| *GRID* *(private archive)* | `07ef92d6254ee2933160322437c4ad6ac9f231ff7ec9d002514cab175996a5ac` |
| *DIAGONAL* *(private archive)* | `f8ad8bf81dd103c4afa8923bb385d0bcf51e5baaa20be24e2a40ac765930a88a` |
| *Brox update* *(private archive)* | `931af1792939c579a5828f6daccf72880a5ba00e1e99006123c8be0c45677bbf` |
| *Brox review* *(private archive)* | `0dc21db5de4ed4aaa669fa97bbf8d46544e05628ed3575cd6ee5dc01b87703df` |
| *Dexter update* *(private archive)* | `8505c40124a0efad2e0707cbf8dc06a6b8789c32cdcf6eb9ac49e93b818e8989` |
| [lab final report](../persistent/astra63_phase2_unified_lab/FINAL_REPORT.md) (the `8ec7dca` B4–B5 baseline) | `6670b16644a32afeca9b743997970d7da7e73773d0f0af2b5de499d25ce07dbd` |

The verifier also pins:
- the five `48342cf` scripts (`tower.py`, `fibres.py`, `extra.py`, `grid.py`, `diagonal.py`), and the README and RUNS files of that directory;
- the spar2 Horn checker and the `54988fc` census container. Both are read as literal data only.

The `df5697d` report and inbox entry reproduce under their own seal convention: report `57eca0e3d125…`, inbox `c8e562cecb3d…`.

**HEAD drift.** HEAD is now `87051c9`, 38 commits after the pin: `87051c9`, `46acead`, `122312b`, `3b65a17`, `cf26c90`, `008e4c6`, `e18da90`, `cd8b270`, `31842f1`, `8c5b37c`, `e359abf`, `870f2ab`, `a772e29`, `c384cbd`, `fbaaf80`, `f04d4b7`, `25e5bf6`, `cafe139`, `476be47`, `f516f52`, `69c7333`, `9f3fd2a`, `39aef84`, `62b18b3`, `ef792d4`, `9df59c3`, `af0a62b`, `a515b6f`, `716421e`, `f2d0266`, `95bac47`, `8d30cf2`, `f2965f2`, `59f6f09`, `80b526c`, `e9c75a2`, `8d884ee`, `89a7946`.
- On the audited paths, `git diff e8b7df3 HEAD` adds only `history/external-mining-20261212/NEON_CHECKLIST.md`, which is not an audited input.
- The post-pin results that bear on this scope agree with it:
  - **`f2965f2`** is the within-family audit of `48342cf`. It verifies TRANSFER, FIBRES, Brox §1, SUPPORT and Dexter, and finds the BROX line 62 gloss erratum (E4).
  - **`716421e`** and **`a772e29`** verify GRID and DIAGONAL, including the 76-subgroup cubing control reproduced here.
  - The three `48342cf` items recorded as refuted in [ACTIVE_ERRATA](ACTIVE_ERRATA.md#L12-L18) are outside the files audited here: `B+2g`, COLLISION, and the resonant $2\pi/T$ mesh.
  - The errata row files the last item under GRID. In fact the $c=2\pi$ mesh is an extension that the *Rivals update* *(private archive)* leaves open. GRID's own mesh $h=\pi/(mT)$ is unaffected.
  - **`39aef84`** states the conditions for the B486 promotion that §1 checks.
  - **`25e5bf6`** and **`f04d4b7`** list `df5697d` as "under Opus audit".
  - **`69c7333`** is Carbon's audit of `f2965f2`. It confirms the $2\sqrt2$ transfer, which agrees with X3.
  - **`e18da90`** (External Audit A) audits the external authors' own documents. It cites `DEXTER.md`, `BROX.md` lines 150–174 and `CONSTRUCTIONS.md`, none of which is audited here. It ticks four items of `NEON_CHECKLIST.md`: three for its own work and one for the GRID and DIAGONAL audits of `716421e` and `a772e29`.
  - **`3b65a17`** (Lane 4 R4) audits Carbon's `9f3fd2a`, not `df5697d`. The "orbit-independent Gauss upper bound" it refutes is Carbon's, not the two-Gauss comparison of C22.
  - **`cd8b270`** and **`008e4c6`** move the completion schema to v2; see §11.
  - **`87051c9`** (Lane 3 R5) audits a separate fixed-receiver theorem, Theorem 2.1 of BIG2-TURN2. It does not touch the files or claims audited here.
- No post-pin commit audits `df5697d`. The B486 ruling is new. The `48342cf` verdicts confirm across families what the within-family audits found.

**Scope.** The audited items are the ones the brief lists:
- `df5697d` §§1–5, itemized in §§1–2 below. Its §3.4 and §5.1 were read but not itemized.
- In `48342cf`: TRANSFER with `tower.py`; FIBRES, the Brox update §1, SUPPORT and the Dexter update; GRID and DIAGONAL.

No web-UI output, secret, clean-room or session-ledger file was read. No `.lake` directory was touched.

## 1. `df5697d` §1: C22, C29 and the B486 ruling

Line references are to the [`df5697d` report](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md). $L=\log2$.

### 1.1 Itemized verdicts

| ID | Claim | Verdict | Evidence |
|---|---|---|---|
| D1 | [§1.1](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L19-L25): the archive predicates `IsDualising`, `IsNodal`, `IsChart`, `IsModel`, `IsGenerator`, `IsStable`, `GlobalSections` and `IsFrame` are satisfied by the stable model; they give exactly $H^0(\omega^{\otimes m})$ with ranks 2 and 3, and the measure-2 shift is $-2L$ | VERIFIED | Paper check against [BMY 105–209](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L105-L209). Standard inputs only: stable reduction, the étale local form $uv=b$, lci adjunction and duality. |
| D2 | [(2)](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L31-L47): $3^m\Lambda_m\subseteq H_m\subseteq4^{-m}\Lambda_m$ for $m=1,2$ at every finite place, wild 2 and 3 included | VERIFIED | Paper: the order bounds of the first inclusion; $v(Da)\ge v(a)-2v(2)$ for $D=X\partial_X$; integrality of $4D(u)/u$ at split and nonsplit nodes. Computed: 245,665 valuation tests at $p\le13$ in all four $(k,l)$ cases, and 104 Gauss rows. |
| D3 | [§1.2](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L49-L55): frame exponents $(-3,-2)$ and $(-6,-6,-4)$ at infinity; quotient divisor $-[0]+11[\infty]$; the frame times $s$ is $\mathcal O(10)$; finite error in $[-6\log3-2\log4,6\log4+2\log3]$ | VERIFIED | Exact. The interval is $[-9.3643,10.5150]$. The exponents agree with Fable's independent mode-1 calculation. |
| D4 | [§1.3](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L59-L63): $ABC/6\le\mathrm{wedge}_2\le ABC$ and $\mathrm{wedge}_1=\sqrt{AC}$ | VERIFIED | Paper. Over 6,000 random determinant-one frames give a minimum ratio to $ABC/6$ of 5.4987 (6 at the identity). The $\mathrm{SL}_2$ Hadamard ratio is 1. |
| D5 | [§1.3](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L65-L70): $A,C$ within $2^{24}$ of $V$; $B$ within $2^{24}$ of $UV$; the log ratio within $48L+\log6$ of $\log U+2\log V$ | VERIFIED | Paper: each region estimate. Numerical (§1.3 below): 149 integrals. |
| D6 | [(1)](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L13-L17), constant 100, and the $O(\log(2+h_0))$ form after Jensen | VERIFIED | The error budget is $\max(9.364,10.515)+48L+\log6=45.58<100$. The measure shift is the explicit $+2L$ inside (1). |
| D7 | [§1 and the decisions](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L17): an $O(1)$ identification with Weil height is false | VERIFIED | Integral grid: the uncorrected term grows by 4.89 between $\lvert a\rvert=1/8$ and $10^{-250}$. See E1. |
| D8 | [§1.4](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L74-L86): the prices $\rho$, $u=(1/18,2/9,1/18)$, the recursion $(C;u_0,u_1,u_\infty)\mapsto(2C-2+2u_1+2u_\infty;u_0/2,u_0/2,u_0)$, $C_n=2-2/(9\cdot2^n)$, and (3) conditional only on literal BMY | VERIFIED (conditional on BMY) | Exact rational arithmetic: equality $2-u_ik$ at $k=1,2,4$; the bound $2-u_i(4,k)$ for $k\le400$; the recursion over 40 depths. Paper check of the local witnesses and of the charges at 2 and 3. |

### 1.2 The B486 ruling

[B486](../../wiki/pages/10-verified-building-blocks.md#b486-the-proposed-quadratic-input-lift-for-bmy) records the BMY input lift as cross-family audited, "C22 and C29 remain QUALIFIED because the archive predicate-to-model binding is inherited". Fable named two reasons and the condition for lifting them ([§3.6](fable52_bedrock_audit_284fe84_bmy_all_eps_abc_and_census.md#L204)): "A complete written proof of the metric comparison, or a formalisation, would lift C22 and C29 to VERIFIED."

1. **The binding.** `df5697d` §1.1 is that written proof for the predicates. I re-read the archive definitions; each predicate is used as the report says:
   - the Jacobian derivation of a presentation with $n$ relations in $n+1$ variables, with the evaluated function placed first;
   - formal unramifiedness of the quotient by the derivation's values;
   - the four model conditions and the chart cover;
   - the affine basic-open form of ampleness;
   - the intersection of generator spans;
   - a rank-and-independence frame over a transcendental coordinate.

   The measure shift $-2L$ follows from `DegreeIdentities` with $n m/2=3$ and $1$. The inputs used are textbook theorems (Stacks Project, *Moduli of Curves* and *Algebraic Curves*), not project assumptions.
2. **The compactness constants.**
   - The finite side no longer needs the integer $J$ from a graph closure. The sandwich (2) bounds the actual determinant lattices at every place, wild ones included. It gives the explicit finite interval of D3.
   - The archimedean side no longer needs a compactness lower bound. §1.3 bounds the masses on both sides region by region, and the wedge lemma of D4 transfers these bounds to the infimum.
   - Both are written out, and I checked them.

The blueprint `39aef84` had made the promotion conditional on five items. They are the literal stable-model binding, the $3^m/4^{-m}$ sandwich for $m=1,2$, the archimedean lower mass, the logarithmic error, and the C29 substitutions. These are D1, D2, D5, D6 and D8, all VERIFIED.

**Ruling.**
- C22 is VERIFIED at paper level, and so is C29 as an implication from literal BMY.
- B486 now reads: **literal genus-two `BogomolovMiyaokaYau` implies (3), $h(z)\le(1+\eta)(D_K+R_K(z))+C(d,\eta)$, for every absolute degree cap $d$ and every $\eta>0$**. The intercept is free and existential.
- The computable majorant mentioned at [L86](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L86) is again conditional, because the conjectured function $A$ has no supplied values.
- Nothing here proves BMY, supplies a printed intercept or touches the Lean archive. Gate C stays 0/6.

### 1.3 The archimedean integrals

The verifier evaluates
$$I_j(a)=\tfrac23\int_{\mathbb C}\lvert z\rvert^{(j-4)/3}\,\lvert z-1\rvert^{-1}\lvert z-a\rvert^{-1}\,dA$$
for $j=0,1,2$ at 48 parameters $a$:
- eight radii from $10^{-250}$ to $1/8$, at four phases each;
- eight further points, five inside the unit disk and three on the unit circle;
- eight points approaching 1: five real, two on the unit circle and one just inside it.

Five control integrals bring the total to $3\cdot48+5=149$.

**Method.** Composite Gauss–Legendre is applied in $s=\log\lvert z\rvert$ and, at each radius, on two half circles centred at the two singular directions.
- Breakpoints sit at widths times $4^k$ around both circles and both peaks.
- The distances to the circles enter exactly, as $\operatorname{expm1}(s)$ and $\operatorname{expm1}(s-\log\lvert a\rvert)$.
- The relative difference between outer orders 20 and 10 is at most $3.2\cdot10^{-10}$.

**Accuracy controls.**
- The closed form $I_2(0)=\tfrac23\pi\Gamma(\tfrac16)\Gamma(\tfrac13)/(\Gamma(\tfrac56)\Gamma(\tfrac23))$ is reproduced to $3.5\cdot10^{-16}$.
- The inversion identity $I_1(a)=I_1(1/a)/\lvert a\rvert$ holds to $10^{-10}$ at $a=3$ and $a=2+5i$.
- The two logarithmic growth rates come out at $4\pi/3$:
  - $(I_1(10^{-250})-I_1(10^{-100}))/(150\log10)=4.188790$, accepted at $10^{-9}$;
  - for $j=0,1,2$ the slopes in $\log(1/\lvert1-a\rvert)$ between $1-10^{-8}$ and $1-10^{-12}$ agree with $4\pi/3$ to $2\cdot10^{-8}$, accepted at $10^{-6}$. The expected deviation at these parameters is $O(\epsilon\log(1/\epsilon))$.
- An earlier QUADPACK version of the integrator missed the narrow peaks and gave a slope of 3.60. That failure was the integrator's, not the claim's, and it was replaced before the receipts below.

**Results.**
- $A/V$, $B/(UV)$ and $C/V$ lie in $[4.2017,20.4325]$; the claim allows $[2^{-24},2^{24}]$.
- $\log B+\tfrac12(\log A+\log C)-\log U-2\log V$ lies in $[2.994,4.863]$; the claim allows $\pm48L=\pm33.27$, before the $\log6$.
- Three mutations are rejected:
  - dropping $U$ from $B$'s comparison;
  - adding $U$ to $A$'s;
  - a bounded uncorrected term.

This is numerical evidence on a grid, not a proof. The proof is the paper estimate, which I checked region by region.

## 2. `df5697d` §§2–5: bridges, depth tests, signed bounds and the GEOM interface

### 2.1 Itemized verdicts

| ID | Claim | Verdict | Evidence |
|---|---|---|---|
| D9 | [(4)](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L92-L104) from the unmarked $C_*$ clause: $w^2=t^6+4t^4+6t^2+4$, discriminant $-2^{16}$, pointed good reduction off 2, the logarithmic test at every valuation ring, mass $<2^{400}$ | VERIFIED | Exact discriminant and an integral Bézout identity with $2^{16}$. Roots have modulus $\le1.4143$ (claim $\le7$). The minimum separation is $2^{-0.853}$ (claim $>2^{-48}$), and the product of the 15 distances is $2^8$. Unscaled masses: 6.875 and 11.090. |
| D10 | [Direct path](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L106): `LineHeightWith` on $\infty;0,1,z$ gives (3) from Sharp Mordell | VERIFIED | Paper, against [Sharp Mordell 391–393](../../statements_only/statements_only/SharpMordellConjecture.lean#L391-L393) and the cited lines. Only sufficiency of the radical is used. |
| D11 | [(5)](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L110-L122): the Legendre model, $0\le v(u)\le v(2)$ for the minimal scale, $\mathrm{archSqNorm}=\max(1,\lvert z\rvert)^{-1}\tfrac34I_1(a)$, and the explicit line, which gives (3) | VERIFIED | Exact: 714 Legendre models with $v_2(u)\in[0,1]$. The slope algebra $(1+\eta/4)/(1-\eta/4)\le1+\eta$ and the logarithm trick are checked; a mutation that loses $\eta H/2$ is rejected. |
| D12 | [Belyi specializations](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L122-L130) $F_4$, $D_8$, $C_*$ with $\delta\le\eta/(b+(b-1)\eta)$ | VERIFIED | Exact coefficient algebra for $b=4,3,8$. A mutation without the $(b-1)\eta$ term is rejected. |
| D13 | [§2.3](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L134-L142): the transfer (6), so that the unmarked estimate alone gives (3) | QUALIFIED | A sketch: the per-step different and support bookkeeping is asserted, not derived. D10 and D11 do not need it (E2). |
| D14 | [§2.4](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L146-L148): $6R_K(j/1728)+B\le5H+6N+O(1)$, and $\delta=1/(36m+41)$ gives exactly $6+1/(m+1)$ | VERIFIED | 4,794 minimal curves and 31,769 local rows at $p\ge5$, with no violation. $b\in\{0,6\}$ at poles and $b\le10$ at integral $j$. The largest $b$ at 2 and 3 is 14, against 36. $6(1+\delta)/(1-5\delta)=6+1/(m+1)$ holds exactly. |
| D15 | [Constants](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L152): the scalar countermodel, so no scalar transfer of the Ackermann budgets; $\operatorname{ack}(4,k)=\operatorname{tower}_{k+3}(1)-3$ | VERIFIED | Exact at small arguments, together with the countermodel inequalities. A mutation to $\operatorname{tower}_{k+2}$ is rejected. |
| D16 | [Register](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L154): `K_qual` = 21 and `K_exact` = 28 with the extra free arrows | VERIFIED | Independent Horn closure from the pinned spar2 rules. Free: 55 gates (9 arrows, 2 already present), minimum 21. Printed: 17 gates, minimum 28. Illegal-arrow controls give 27 and 20. |
| D17 | [§3.1](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L160): $1+80=81$ and $1+2400=2401$ are S1b lifts, so no separator of the proposed kind exists | VERIFIED | PARI reproduces all 1,350 frozen rows and radicals, including $(30;1,80,81)$ and $(210;1,2400,2401)$. Exactly, $-80=1-3^4$ and $-2400=1-7^4$ are the first outgoing parameters on the $u_1=3$ and $u_1=7$ branches. |
| D18 | [(7)](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L168-L173): $\delta_2\in\{3,9/4,2\}$ over all 32 dyadic classes | VERIFIED | PARI maximal orders for 128 fields ($\nu<8$, $a$ odd mod 16, two lifts each) give the table, periodic mod 4. Full discriminants match at $N=3,5,7,9,11$. |
| D19 | [§3.2](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L175-L179): $\lambda_4=N^4e^{-4D_K}$, maximum $81/64000$ at $N=3$, and 24 of 25 at most 1 without 2 | VERIFIED | Exact. A mutation dropping the dyadic factor is rejected. |
| D20 | [§3.3](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L195-L207): the depth table at the distinguished prime | VERIFIED | Newton polygons at $N=3,9,5,27$ and depths 2–4 give $(r/2,r)$, $(r/4,r/2)$, $(r/8,r/4)$. |
| D21 | [(8)–(9)](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L219-L229) | VERIFIED | Paper: covolume, Cauchy–Binet and the trace dual. Exact shortest weighted max-norm vectors satisfy (9) in all 40 cases tested; the minimum gaps are 0 below (the bound is attained) and 0.1208 above. |
| D22 | [§4.2](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L235-L243): the Wronskian $34560\psi_6=69120yP(x^2)$, the factorization of $P$, and $j'$ | VERIFIED | SymPy: the determinant reduced modulo $y^2=x^3-x$. PARI `elldivpol` agrees, and $j'$ is exact. The derivation $y\partial_x+\dots$ is rejected. |
| D23 | [§4.3](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L249-L265): the all-path étale average, (10), the $J_j$ formulas, and (11) | VERIFIED | Exact on 40 random inputs at depths 2 and 3. Mutations rejected: coefficient 18057, and exponent 8 for 12. |
| D24 | [§4.4](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L269-L290): the census sign table, and no universal unit radius at depths 3 and 4 | QUALIFIED | Replay only. The audited checker reproduces profile digest `7552f592…`, but the Graeffe certificates were not recomputed independently (N2). |
| D25 | [(12)](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L294-L308) with exceptional set $O_{\theta,\epsilon}(X^{1-\theta+\epsilon})$, so $X^{63/64+\epsilon}$ at $\theta=1/64$; the $\lambda_4$ exponents $4r-12+18\theta$ and $4r-24+30\theta$ | VERIFIED | Paper: $O(2^{\omega(T)})$ root classes modulo $T^2$; for large $T$, the unit spacing of $a^2-sb^2=-c$; then the different bound and (9). Exact: $13125/4096$ and $66061/16384$, giving $-4933/4096$ and $-525/16384$. A mutation to $\theta=1/32$ is rejected. |
| D26 | [Finite certificates](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L310): $2h(u_2)\le\log(2p^4)$; $2h(u')\le4h(u)+\log(1+\sqrt{10})$; the tests $2^{64}p^{256}\le U^{105}$ and $5^{512}p^{1800}\le U^{465}$; passes **64,64,64** and **64,17** | VERIFIED | PARI on the first 64 primes above $2^{58}$: identical pass counts, and $U$, $V$ squarefree in all 64. The Mahler measures are exact. N1 concerns the constant. |
| D27 | [(13)](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L337-L349): `finLogNorm` for potential elliptic products, split multiplicative fibres included; $E_1$ gives $v(2)/2$; binding of the $C_*$ and $F_4$ Jacobians | VERIFIED | Paper, against [Lang–Silverman 17–91](../../statements_only/statements_only/LangSilvermanConjecture.lean#L17-L91). Upper bound: the minimal product generator, with $d\log$ at smooth centres and at split crossings. Lower bound: the vertical DVR at a smooth special component. PARI: $E_1$ has $\Delta=64$, $j=1728$ and conductor 32. Its quotients of $C_*$ have $j=128$ and $1728$. |
| D28 | [§5.3–(14)](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L355-L374): the $\mathfrak{sl}_2$ frames, and (14) equivalent to (3) through $\delta\le\xi/2$, $m\ge1/\xi$ | VERIFIED | Exact: the Killing matrix, $(\operatorname{ad}J)^3=-\operatorname{ad}J$, $[J_\tau,v_\tau]=iv_\tau$, and $v_\tau^*Kv_\tau=16y^2$. The converse algebra $1-\xi/2\ge(1-\xi)(1+\xi/2)$ holds. A Killing entry of 4 is rejected. |
| D29 | [(15)](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L376-L380): the sufficient printed budget | QUALIFIED | The height comparisons hold over every number field (E5), but the dyadic bookkeeping of $6L$, $5L$ and $7L$ is not derived. |
| D30 | [(16)](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L384-L401): the all-depth identity, $b_j(1)=w_j$, $\sum w_j4^j=2^{n-2}-1+2^{-n}$, prices **52, 20, 4**, and the threshold $3467/1008$ against $9/2$ | VERIFIED | Exact for $n<12$. $512/63-13/16-31/8=3467/1008$. |

### 2.2 Notes on the bridges and the signed result

- **Two independent routes to (3).**
  - D10 uses only the marked genus-zero `LineHeightWith` clause of Sharp Mordell.
  - D11 uses only the elliptic Néron upper clause of Height. It goes through the elementary integral bounds of §1.3, which do not depend on BMY.
  - Either route with D14 gives every sharp Szpiro exponent $6+1/(m+1)$. Neither needs §2.3.
  - The report's decisions say "just the unmarked genus-two, first-differential clause in Sharp Mordell suffices". That claim *does* go through §2.3, so it carries D13's qualification.
- **The register is unchanged.** The new free arrows end at generated files, and every mandatory block of the frozen rules still misses its complement. My closure is independent of the audited checker and gives the same 21 and 28.
- **The exceptional-set count of (12).** Integers with $T>X^\theta$ in $f(p)=T^2s$ are counted with:
  - $O_\epsilon(T^\epsilon(X/T^2+1))$ residue classes through $T\le X^{2/3}$;
  - for larger $T$, the quadratic-order units.

  The crude prime-to-integer comparison gives $O_{\theta,\epsilon}(X^{1-\theta+\epsilon})$ exceptional primes. At $\theta=1/64$ this is the brief's $O_\epsilon(X^{63/64+\epsilon})$. The depth-two branch and the depth-three branch both lose only the stated differents. I re-derived the coefficients
  $$\tfrac{15}{16}\cdot\tfrac78\cdot\tfrac{125}{32}=\tfrac{13125}{4096},\qquad \tfrac{31}{32}\big(\tfrac{15}{16}\cdot\tfrac{125}{32}+\tfrac12\big)=\tfrac{66061}{16384}.$$

## 3. `48342cf`: transfer, exceptional fibres, support, grid and diagonal

Paths are under *history/external-mining-20261212* *(private archive)*.

### 3.1 Itemized verdicts

| ID | Claim | Verdict | Evidence |
|---|---|---|---|
| X1 | *TRANSFER* *(private archive)*: $v=(1+2u^2w)/d$, $1-v^4=-2w(2uv/d)^2$, and $L_n(\sqrt{-2})=K_{n+2}(\sqrt{-2})$ | VERIFIED | SymPy proves the identity, $w=(dv-1)/(2u^2)$ and $M(v)=w^2$ modulo $w^2=1-u^4$. PARI `nfisisom` gives $L_1(\sqrt{-2})\cong K_3(\sqrt{-2})$, both of degree 8. A $+2w$ mutation is rejected. |
| X2 | *TRANSFER* *(private archive)*: $\lvert D_{L_n}-D_{K_{n+2}}\rvert\le\tfrac32\log2$ | VERIFIED | Paper: both towers to $C$ have relative discriminant dividing $(8)$. On the test field the discriminants are equal, so the difference is 0. |
| X3 | *TRANSFER* *(private archive)*: $(2\sqrt2)^{-1}\le(\lambda_m(L_n)/\lambda_m(K_{n+2}))^{1/m}\le2\sqrt2$ for every $m$ | VERIFIED | Paper: $I_m(C)=I_m(A)\mathcal O_C\mathfrak D_{C/A}^{-m}$, then multiply by $(2\alpha)^{m-1}$ and take traces of $y$ and $\alpha y$. PARI transports witnesses for $m=1,2,3$ with no failures, at worst ratios 0.929, 0.888 and 0.943 of the bound. Traces do not always lie in $2I_m(A)$, so the factor 2 is needed (that mutation is rejected). |
| X4 | *TRANSFER* *(private archive)*: $y^8/x'=2^{1+\lfloor(q\bmod16)/2\rfloor}\prod p^{8(l_p-\gcd(k_p,d_p))/d_p}\in\mathbb Z_{>0}$ | VERIFIED | Exact on all 6,596 admissible triples, computed from the lab element (B5) and from Brox (3) with SUPPORT (3). The floor-for-ceiling mutation is rejected. |
| X5 | *TRANSFER* *(private archive)*: gain at least $p^{3/4}$ per power, that is $(3/28)\log c$, over `8ec7dca` B4–B5 on $(16,p^7,p^7+16)$ | VERIFIED | The ratio is divisible by $2^3p^6$ at every odd $p<60$. Per-power exponents lie in $[0.8137,0.9866]$, at least $3/4$. |
| X6 | *Brox (1)* *(private archive)* with *(2)–(3) and Hölder* *(private archive)*: $\ll e^{-2M/3}X^{5/6+2\theta/3}(1+\log X)^{22/3}$, hence $11/12$ at $\theta=1/8$ | VERIFIED | Paper: $\sum W^{2/3}\le(S_{16}^2S_8)^{2/3}\ll X^{1/6}(1+\log X)^{22/3}$ and Markov at threshold $e^M/(10X^{1+\theta})$. Exact exponent algebra. Hölder instance: 360.0 against 1246.2. |
| X7 | *FIBRES* *(private archive)*: $E(c,M,\theta)\ll e^{-M/2}c^{19/32+\theta/2}\sqrt{w_{16}(c)}(1+\log c)^{7/2}$, hence $21/32$ at $\theta=1/8$ | VERIFIED | Paper: power $1/2$ and Cauchy–Schwarz in $b$; $\sqrt{S_{16}S_8}\ll c^{3/32}(1+\log c)^{7/2}$. The largest Cauchy–Schwarz instance ratio is 0.9063. |
| X8 | *FIBRES second filter* *(private archive)*: $3/16$ for squarefree $c$, and $1/16$ also with $a+c$ squarefree | VERIFIED | Exact exponents: $w_{16}(c)=c^{-15/16}$ saves $15/32$, and $x'$ saves another $1/8$. The threshold mutation $c^{17}$ for $c^{18}$ is rejected. |
| X9 | Finite controls of *Brox* *(private archive)* and *FIBRES* *(private archive)* | VERIFIED | Independent recount: 3,400,543; 11,128; 2,034; 4,427; 978; slices 297 and 148 at $c=4096$. |
| X10 | *SUPPORT (1)–(2)* *(private archive)*: $\big((1-\delta)C_n-1+2^{-n-2}\big)\log c$, so $(1/16-\delta)\log c$ at depth 2 and $(1+1/32-2\delta)\log c$ at depth 3 | VERIFIED | Paper: product formula, height doubling and the tame denominators on the family $b=r^{2^{N_0+2}}$. Exact: $1/(2M)$ with $M=2^{n+1}$. Like `f2965f2`, this covers nonstopped paths; stopped ones are discarded as stated. |
| X11 | *Dexter budgets* *(private archive)*: $\sum A_{j,\pm}=C-1+2^{-n}$; $W_{j,\pm}\ge(A_{j,\pm}-\eta-\delta C)H$ with $\eta=3\cdot2^{-n-2}$; the pole of $u_1$ pays $(5/32-2\delta)H$ at depth 3 | VERIFIED | Exact over depths: $\sum A$, both values of $\eta$, and $1/4-3/32=5/32$. Paper: $W_{j,\pm}\le A_{j,\pm}H+O(1)$ through $1-1/e\le k(1-1/q)$. The $\eta=2^{-n-2}$ mutation is rejected. |
| X12 | *SUPPORT (3)* *(private archive)* and the *stress table* *(private archive)*: $x'=xU^8/(uN)^2\in I_8$ with ratio $U/N^{1/4}$; at $r=3,5,7$: $U=1,3,1$ and residual denominators $1$, $6561$, $1$ | VERIFIED | Exact recount: $c$ squarefree; $U=1,3,1$; denominators $U^8=1,6561,1$; and $2N^{3/4}U/c^{15/16}<1<N/c^{15/16}$ by sixteenth powers. The quadratic-class option of *L45–L50* *(private archive)* imports a reviewed binary-form bound and was not itemized. |
| X13 | *Dexter split orientation* *(private archive)*: $x$ generates $I_8$, lies in $\Theta\mathbf Q$ and attains $\lambda_8^{1/8}=2^{-31/8}D^2/(P\sqrt T)\cdot(\lvert d\rvert\max(\lvert v\rvert,\lvert v\rvert^{-1}))^{1/2}$ on $c=B^2+16$ | VERIFIED | PARI on 12 fields ($B=9,21,3^8,5^8,7^8,3^{16}$, both orientations): $v_2(s)=11$, slopes $11/8$, $v_2\operatorname{disc}(f)=101$, field exponent 31. $x$ generates $I_8$, but $2x$ does not, and $2^{-11}$ leaves residual norm $2^{248}$. The archimedean closed form is exact at $B=9,21$. The corrected minus sign in $s$ is essential, and the plus sign is rejected. |
| X14 | *GRID on the line* *(private archive)*: $(8/\pi^2)A\le\liminf M_T\le\limsup M_T\le A$, with limit $A$ if $m_T\to\infty$ | VERIFIED | Paper: the nearest sample has argument at most $\pi/(4m)$, and $\operatorname{sinc}^2(\pi/4)=8/\pi^2$. Synthetic spectra with $A=0.7$ give $M_T$ between 0.593 and 0.698. A twice-coarser mesh is rejected. |
| X15 | *GRID off the line* *(private archive)*: $T^{-1}\log(1+M_T)\to B$ | QUALIFIED | The argument is sound (Gaussian annihilator, Poisson periodization, $J-J'/T$, double zeros), and `716421e` §4 rewrites it. Its interchanges are sketched and finite runs certify nothing. Synthetic slope 0.1887 for $B=0.2$. |
| X16 | *GRID frequency count* *(private archive)*: $O(T\log\log(10+T))$ frequencies | VERIFIED | Fixed $m$ only (E3). |
| X17 | *DIAGONAL criterion* *(private archive)*: (1)⇔(2); meromorphic suffices under density zero; the positive-abscissa version | VERIFIED | Paper: nonnegative coefficients $\lvert C_G(g^j)\rvert\mathbf1_{g^j\not\sim h^j}$, monotone interchange, partial summation. |
| X18 | *DIAGONAL control* *(private archive)*: 14,400 pairs; the 24 order-ten cubings contribute 10; $-I\to I$ contributes 120; permutation characters cannot see cubing | VERIFIED | Exact on $\mathrm{SL}_2(\mathbb F_5)$: 120 elements, 9 classes. Every fixed-point count is $\lvert C(g)\rvert$ or 0. All 76 subgroups were checked, as `716421e` §7.2 also did, so this is a reproduction rather than a new control. |

### 3.2 Notes

- **TRANSFER does exactly what it says.** It replaces the terminal field $K_{n+2}$ by $L_n$ at a power-independent cost of at most $(2\sqrt2)^{\pm1}$ per $m$-th root. Neither the new mark nor an arbitrary direction transfers. `f2965f2` improves the total factor on the odd-$\nu$ slice, and `af0a62b` refines $x'$ by $2^{-8\delta}$ ($8\delta=27,28,31$). Both are consistent with X1–X5 and outside this audit's verdicts.
- **The exceptional fibres.** X6–X9 are density statements. A thin infinite exceptional family is not excluded, as *FIBRES List A* *(private archive)* says.
- **The support obstruction is about the specified trace-dual problem.** As *SUPPORT* *(private archive)* itself says, it does not forbid an independent proof of abc on the original base.

## 4. FAILED / REFUTED / NEGATIVE REGISTER: errata and nits

No audited claim is REFUTED. The register records one confirmed negative result, one reversed gloss, three scope corrections and two nits. None of them changes a verdict.

- **E1 (`df5697d`, [decisions](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L5) and [§1](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L17)): confirmed negative result.**
  - An $O(1)$ identification of the determinant degree with Weil height is false for this family (D7). The correction $\operatorname{avg}(\log U+2\log V)$ is unbounded: the uncorrected term is 5.92 at $\lvert a\rvert=1/8$ and 10.81 at $\lvert a\rvert=10^{-250}$.
  - Scope: the fixed genus-two family of (1). Only the log-corrected form (1) holds.
  - Context: no upstream statement had claimed an $O(1)$ error.
    - [Wave 17 (1)](../wave-17/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification.md#L81-L85) states $\bar\kappa=\tfrac53h(\lambda)+O(\log(2+h(\lambda)))$.
    - [Fable's mode 3](fable52_bedrock_audit_284fe84_bmy_all_eps_abc_and_census.md#L200) bounds the collar contribution by $O(\log(2+\lvert\log\lvert b\rvert\rvert))$.
  - The refutation is therefore useful confirmation, not a correction of an earlier result.
- **E2 (`df5697d`, decisions and §2.3).** The claim "just the unmarked genus-two, first-differential clause in Sharp Mordell suffices" rests on the transfer (6), which is a sketch (D13). The arrow Sharp Mordell ⇒ (3) is nevertheless VERIFIED, by the direct path (D10).
  - The same direction, from the $C_*$ inequality to (3), is recorded at paper level in [B506](../../wiki/pages/10-verified-building-blocks.md#b506-a-single-fixed-genus-two-receiver-for-qualitative-abc), from `365199d` and `c6f0ed7`. This audit did not re-audit that record. The unmarked-clause claim therefore stands with B506, and the text of `df5697d` alone does not establish it.
- **E3 (`48342cf` *GRID* *(private archive)*).** The statement "the number of frequencies can be $O(T\log\log(10+T))$" needs a scope.
  - The grid has about $2L_TmT/\pi$ points.
  - The count is $O(T\log\log(10+T))$ for fixed $m$ and $L_T=\log\log(10+T)$. Fixed $m$, already $m=1$, decides whether $\liminf M_T=0$.
  - The exact limit $A$ needs $m_T\to\infty$, which multiplies the count by $m_T$.
  - This agrees with `716421e`.
- **E4 (`48342cf` *BROX line 62* *(private archive)*): reversed gloss.** "(3) spends precisely the extra split-prime different" reverses the bookkeeping.
  - The positive residual of $x$ is *unspent* different.
  - SUPPORT's $x'=xU^8/(uN)^2$ is what spends it (*SUPPORT L43* *(private archive)*).
  - `f2965f2` §5.2 found this first, after the pin. No bound or count in the audited files uses the gloss.
- **E5 (`df5697d` [(15)](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L380)).** The two height comparisons used there hold over every number field, by this re-derivation:
  - **$h(z)$ against $2h(u)$.** For $z=M(u)$ the homogeneous forms $(Y-X)^2$ and $2(X^2+Y^2)$ have resultant $2^4$. The only finite loss is above 2. There a case split on $v(Y-X)$ bounds it by $2v(2)$, that is $2L$ after normalization. At infinity, $\max(\lvert1-u\rvert^2,2\lvert1+u^2\rvert)$ lies in $[4-2\sqrt2,4]$ on the unit disk. Hence $h(z)-2L\le2h(u)\le h(z)+2L$, which is stronger than the printed $h(z)+3L$.
  - **$h(1-u^4)$ against $4h(u)$.** For $(Y^4-X^4:Y^4)$ the finite places are exact, and infinity costs at most $L$ either way.
  - **Still undone.** The per-step constants are asserted without derivation, and the verifier checks them on rational inputs only:
    - $6L$ for the first step;
    - $5L$ for each later step;
    - $h(u_n)\le2^{n-2}(H+7L)$;
    - $H\le5L$ on stopped paths.
- **N1 (`df5697d` [§4.5](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L310)).** The step constant $\log(1+\sqrt{10})$ is valid with room.
  - On rationals $2h(u')-4h(u)$ stays below $\log2$, its supremum, which is approached as $u^2\to2^{-1/2}$.
  - At complex places the largest sampled local factor is 3.4134, against $1+\sqrt{10}=4.1623$. The factor is exactly 3 at $u^4=e^{i\pi/3}$.
- **N2 (`df5697d` §4.4).** The census sign table, and the conclusion that no unit radius works for all inputs at depths 3 and 4, rest on the audited checker's Graeffe certificates. They were replayed (the profile digest reproduces), not recomputed.

**Suggested errata row.** This audit makes no tracked edits. The landing coordinator may add this row to [ACTIVE_ERRATA](ACTIVE_ERRATA.md#L5-L6):

```text
| `df5697d` / `48342cf` | §2.3 "unmarked C_* clause alone suffices"; (15) per-step constants; GRID L34 frequency count; BROX L62 "spends" gloss | **QUALIFIED / ERRATUM** | Get (3) from the direct LineHeightWith path (D10) or Height line (5) (D11), not from §2.3 (6). The (15) height comparisons hold over every number field, but 6L/5L/7L are underived. The O(T log log(10+T)) count holds at fixed m; the limit A needs m_T -> oo. The BROX L62 residual is unspent different; SUPPORT's x' spends it. C22 and C29 VERIFIED at paper level (C29 conditional on BMY). | `opus55_df5697d_48342cf` |
```

## 5. List B — LOAD-BEARING PROVED: unconditional and exact-scoped results verified here

Downstream lanes may rely on these results. Each paper proof was checked step by step, and each computation was redone by the independent verifier, which rejects all 43 of its mutation controls (§10).

1. **C22 at paper level (D1–D7).**
   - For the fixed genus-two family, (1) holds unconditionally with explicit error at most 100. The budget is 45.58.
   - Hence $\bar\kappa=\tfrac53h(\lambda)+O(\log(2+h(\lambda)))$ at bounded degree.
   - Its parts are each verified:
     - the predicate binding;
     - the sandwich (2) at every finite place, with the $\mathcal O(10)$ frames and the finite interval;
     - the wedge bounds;
     - the two-sided archimedean mass bounds.
2. **Unconditional ingredients of the bridges:**
   - the curve data of (4), D9;
   - the Legendre facts of (5), D11;
   - the Belyi coefficient algebra, D12;
   - the local inequality $6R_K(j/1728)+B\le5H+6N+O(1)$ and the exact $\delta$ algebra, D14;
   - $\operatorname{ack}(4,k)=\operatorname{tower}_{k+3}(1)-3$ and the scalar countermodel, D15;
   - the register closure, which stays at 21 and 28 under the frozen rules, D16.
3. **The unconditional signed bounds (12).**
   - At $\theta=1/64$ they hold outside $O_\epsilon(X^{63/64+\epsilon})$ primes, with the coefficients $-4933/4096$ and $-525/16384$.
   - The 64-prime certificates pass 64, 64, 64 and 64, 17.
4. **Exact local arithmetic of `df5697d` §§3–5:**
   - the lifts $1+80=81$ and $1+2400=2401$;
   - (7) on all 32 dyadic classes, and $\lambda_4=N^4e^{-4D_K}$;
   - the depth table;
   - (8)–(9);
   - $34560\psi_6$;
   - (10)–(11);
   - (13);
   - the equivalence (14)⇔(3) on the slice;
   - (16), with prices 52, 20 and 4 and the threshold $3467/1008$.
5. **TRANSFER (X1–X5):**
   - $L_n(\sqrt{-2})=K_{n+2}(\sqrt{-2})$;
   - $\lvert D_{L_n}-D_{K_{n+2}}\rvert\le\tfrac32\log2$;
   - the factor $(2\sqrt2)^{\pm1}$ per power;
   - the identity for $y^8/x'$;
   - the gain of at least $p^{3/4}$ per power on $(16,p^7,p^7+16)$.
6. **Fibres and support (X6–X13):**
   - Brox $11/12$;
   - FIBRES $21/32$, $3/16$ and $1/16$, with all finite counts;
   - SUPPORT $(1/16-\delta)$ and $(1+1/32-2\delta)$ on nonstopped paths, and the stress rows of its (3);
   - Dexter's budgets, including $(5/32-2\delta)H$;
   - the exact split minimum on $c=B^2+16$.
7. **GRID and DIAGONAL (X14, X16–X18):**
   - the on-line sandwich $[(8/\pi^2)A,A]$, with limit $A$ when $m_T\to\infty$;
   - the frequency count at fixed $m$;
   - the DIAGONAL criterion, with its $\mathrm{SL}_2(\mathbb F_5)$ control.

## 6. List A — CONDITIONAL / PARTIAL / NUMERIC results and open obligations

Each item names what is missing and the smallest step that would promote it.

**Conditional implications.** These are verified as implications. Their conclusions are not load-bearing.

1. **B486, that is C29 (D8).**
   - The implication: literal genus-two BMY implies (3), $h(z)\le(1+\eta)(D_K+R_K(z))+C(d,\eta)$, for every absolute degree cap $d$ and every $\eta>0$, with a free existential intercept.
   - Missing: BMY itself. The intercept has no executable modulus.
   - The implication needs no further check. The conclusion needs BMY.
2. **The zero-BMY bridges (D10, D11 with D14).**
   - Sharp Mordell implies (3) by the direct `LineHeightWith` path. Height implies (3) through the explicit line (5).
   - Each gives sharp Szpiro with exponent $6+1/(m+1)$.
   - Missing: Sharp Mordell, or Height.
3. **The computable majorant at [L86](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L86).** It is conditional on values of the conjectured function $A$, which are not supplied.

**Sketches and replay-only items (QUALIFIED):**

4. **D13, the transfer (6) of §2.3**, which carries the unmarked $C_*$ clause. Missing: a written per-step derivation of the different and support bookkeeping, checked independently.
5. **D29, the budget (15).** The height comparisons hold over every number field (E5). Missing: a derivation over every number field of $6L$, $5L$, $7L$ and of $H\le5L$ on stopped paths.
6. **D24, the census table of §4.4.** It is replay-only. Missing: an independent Graeffe recomputation.
7. **X15, GRID off the line.** The interchanges are sketched. Missing: a written proof of the interchanges, for which the rewrite in `716421e` §4 is the candidate.

**Open as the audited files state them:**

8. **`df5697d`:**
   - (14) in general;
   - (15) itself;
   - the depth-four simple-contact estimate of §5.5.
9. **Exceptional families.** FIBRES and Brox are density results, so a thin infinite exceptional family is not excluded.
10. **SUPPORT's quadratic-class option.** It imports a binary-form bound that was not audited here.
11. **GRID's exact limit $A$.** It needs $m_T\to\infty$, at a factor $m_T$ in the frequency count (E3).

## 7. HUNCHES & UNEXPLORED BRIDGES

None. This is a pure audit, and it records no hunches or half-proofs.

## 8. DO-NOT-REDO & KILL CRITERIA

**Settled; do not redo:**
- **The two `594a818` reasons against C22 and C29.** Both are discharged by `df5697d` §1, and checked here as D1–D8.
- **An $O(1)$ identification of the determinant degree with Weil height.** It is false (D7, E1).
- **A printed intercept by scalar transfer of the Ackermann budgets.** The scalar countermodel blocks it (D15).
- **The BROX line 62 spending gloss.** It is reversed: SUPPORT's $x'$ is the spending step (E4).
- **The resonant $2\pi/T$ off-line mesh.** `716421e` §5 refuted it after the pin, and GRID's own mesh is unaffected.
- **The DIAGONAL 76-subgroup control.** It has now been done twice: `716421e` §7.2 and X18.

**Kill criteria:**
- **IF** §2.3 (6) cannot be written with an explicit different and support loss at each step, **THEN** drop "the unmarked $C_*$ clause alone suffices" and keep the direct path (D10) and the Height path (D11).
- **IF** some number field gives a step loss above $5L$ in (15), or a stopped path with $H>5L$, **THEN** (15) as printed fails and its budget must be re-priced. The height comparisons of E5 stand either way.
- **IF** an independent recomputation of the §4.4 Graeffe certificates disagrees with the frozen profiles, **THEN** D24 becomes REFUTED, and the depth-3 and depth-4 unit-radius conclusion is withdrawn.
- **IF** the simple-contact averages of §5.5 fall short of $3467/1008$ units of $\log p$ on the prime family of (12) with $\log U\sim4\log p$, **THEN** the depth-four simple-contact route gives no negative bound for $\lambda_{32}$ there. New primes would be needed, as [§4.5](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L308) already says of the lower estimate at depth four.

## 9. Gate C

**0/6 universal anchors closed** ([ledger](../../STRENGTH_LEDGER.md#L12-L23)).

| Anchor | Effect of the audited results |
|---|---|
| ABC | B486 is now a verified paper implication from BMY, with a free intercept. The bridges are conditional on Sharp Mordell or Height, and (12) is a signed bound on a subfamily. There is no unconditional abc and no printed intercept. |
| AXD | None. |
| ERH | None. GRID is a finite-frequency criterion, not a zero-free region. |
| ARTIN | None. DIAGONAL makes no deduction of Artin holomorphy. |
| DED | None. |
| GEOM | (13) prices the vertical log lattice for potential elliptic products. On this slice (14) is equivalent to (3); it is not proved. |

## 10. Replay receipts and the independent verifier

All runs used the authorized 8-vCPU AWS CPU host. The software was:
- Python 3.12.3, with SymPy 1.14.0, NumPy 2.5.5, SciPy 1.18.1 and mpmath 1.3.0, for the verifier and the `48342cf` scripts;
- system Python 3.12.3, for the `df5697d` checker;
- PARI/GP 2.15.4.

Wall and user times are in seconds; peak memory is the maximum resident set in KiB.

| Run | Options | Result | Wall | User | Peak KiB | stdout SHA-256 |
|---|---|---|---:|---:|---:|---|
| `df5697d` checker | `--selftest --root .` | exit 0; register `(55, 21) (17, 28)`; 20 negative controls; primes `[64, 64, 64, 64, 17]`; `PASS profiles 7552f592…` | 125.35 | 131.21 | 109,820 | `9cdfddb1b13f27da732907867a74fa6b64984c298beb1c498a609eb89e50c735` |
| `lead/tower.py` | none | exit 0; 6,596 triples | 0.24 | 0.23 | 36,716 | `04944653c774014caf0903f0269b885b51ff80bffdd9ad9b7a76bd638f8efbbb` |
| `lead/fibres.py` | none | exit 0; split fields and counts | 1.59 | 1.58 | 37,416 | `c2eefdd80d1f301457fc8fd80349a7c9af191bada08325956e8bdc44cd19f083` |
| `lead/extra.py` | none | exit 0; stress rows $r=3,5,7$ | 0.75 | 0.73 | 39,824 | `6fe339f4e6c8db693a6b1bed2890fe1fd6df55b4d1883d2caf8628bf6a93c692` |
| `lead/grid.py` | none | exit 0; synthetic rates | 0.01 | 0.01 | 10,264 | `8b3a2d3ee9a034e9dbab8db16e0a02529031be7346189445a689298af0170076` |
| `lead/diagonal.py` | none | exit 0; 14,400 pairs | 0.03 | 0.03 | 10,624 | `c592f106b9a88e567efaad7a0394f74a2d60a3e3ca4b37e1aa24d376d1202b79` |
| this verifier | `--root PIN --tar ARCHIVE --selftest --jobs 7 --json OUT` | exit 0; 19 stages; 135,477 checks; 43 mutations rejected; PASS | 53.18 | 231.66 | 171,792 | `6d471a6d58f2adb58eb3837e696d6f1f5930a822c7feb3a30802b6d5e5d5d15b` |

**Verifier.** SHA-256 `3a2a8f868045afe6188b8eb9603420d4c9264687d011d0f5ede450d50c5297d6`.
- It imports nothing from the audited checkers and runs none of them.
- Pinned files are read as bytes, or as literal data through `ast`. The literal data are the frozen spar2 Horn rules and the `54988fc` census container.
- Every GP block is linted for balanced parentheses and terminating semicolons, and an echoed closure fails the run.
- The archimedean integrator is described in §1.3.
- Trusted, not formally verified:
  - PARI's `nfdisc`, `polcompositum`, `nfisisom`, `qfminim`, `elldivpol`, `factor`, `issquarefree` and `isprime`;
  - SymPy, NumPy, SciPy `quad` and mpmath.
- Its `deliverables` stage reads the published entry. It is rerun on the compute host after publication, and the handback reports that run.

The `--selftest` mutation controls are grouped by stage:
- custody: one digest digit changed; the `df5697d` seal without zeroing;
- C22: dropping $3^m$; $2^{-m}$ for $4^{-m}$; the wrong weight $y=r^{-3}Y$; swapped ranks in the measure shift;
- arch: $B$ against $V$ without $U$; $A$ against $UV$; a bounded uncorrected term;
- wedge: proportional rows for a repeated character;
- bridges: a perturbed sextic; the log trick losing $\eta H/2$; Belyi slack without $(b-1)\eta$; $\operatorname{tower}_{k+2}$ for $\operatorname{ack}(4,k)$;
- Szpiro: $\delta=1/(36m+40)$; tame weight 5;
- register: the printed Height arrow kept at 28; `K_exact` without the pair block;
- dyadic: $5/2$ for $9/4$; $\lambda_4$ without the dyadic factor;
- all-path: exponent 8 for 12; coefficient 18057;
- signed: $\theta=1/32$; dropping $p^2+1$ from $U$; the height step without its constant; the real-place constant 2 at complex places;
- Bost: the upper bound without $D/2$; the lower bound $m(h-D)+D/2$;
- Wronskian: the derivation $y\partial_x+(3x^2-1)\partial_y$;
- geom: $C_n=2-1/(9\cdot2^n)$; Killing $K_{11}=4$; (15) with $h(z)-L\le2h(u)$;
- transfer: $+2w$; traces always in $2I_m(A)$; floor for ceiling;
- counting: weight $1/\operatorname{rad}$; threshold $c^{17}$; $\eta=2^{-n-2}$;
- Dexter: plus sign in $s$; $2x$ generating $I_8$; $2^{-41}$;
- grid: a twice-coarser mesh;
- diagonal: permutation characters detecting cubing.

```sh
python3 -B attacks/checks/opus55_audit_w20_df5697d_and_48342cf_core_check.py --root . --selftest --jobs 7 --json OUT.json
python3 -B attacks/checks/opus55_audit_w20_df5697d_and_48342cf_core_check.py --root . --stages custody --deliverables
```

**Light local tooling.** The coordinating workstation ran only light tooling:
- `git show`, `git diff` and `git log`; `shasum`;
- `ast.parse` syntax checks, a YAML parse of the completion record, and the static GP lint;
- the privacy and denylist scans, and the link and anchor checks;
- the scoped wiki validator dry run (`entry` and `markdown` on the draft entry only);
- `tools/land_result.py --preflight --skip-wiki --strict-schema`, on the report and verifier before publication and on all three deliverables after it;
- two elementary evaluations: the closed form for $I_2(0)$, and a two-second grid for the minimum $4-2\sqrt2$ in E5.

Apart from these two evaluations, every replay and every numerical check reported above ran on the compute host.

## 11. Completion record

**Seal convention.**
- The verifier hash is the ordinary file SHA-256.
- Each Markdown file's SHA-256 is taken over its complete UTF-8 bytes after replacing only the 64-hex values on its own `report` and `inbox` lines below by 64 zeros. This avoids self-reference.
- The submission tool assigns the inbox name, so the `inbox` line gives the unique agent and topic pattern.
- The handback supplies the literal file hashes and the assigned name.

**Schema.** The brief asks for the 8-field record. After the pin, `cd8b270` and `008e4c6` moved [the schema](../../tools/LANE_COMPLETION_SCHEMA.md#L30-L47) to v2. It adds `hunches` and `do_not_redo` for Wave 20 deliverables, keeps 8-field records valid, and admits only unconditional or exact-scoped results under `proved`. This record therefore carries all eight v1 fields plus those two, and the conditional implications sit under `open_assumptions`.

```yaml
completion_record:
  proved: "Unconditional or exact-scoped results verified at pin e8b7df3 (48 claims: 44 VERIFIED, 4 QUALIFIED, 0 REFUTED; 43/43 verifier mutations rejected). df5697d: C22 at paper level, namely (1) with explicit error at most 100 (budget 45.58) and the O(log(2+h)) form, the 3^m/4^-m sandwich (2) at every finite place including 2 and 3, the O(10) frames and finite interval, the wedge bounds and the two-sided archimedean mass bounds; the signed bounds (12) at theta = 1/64 outside O_e(X^(63/64+e)) primes with -4933/4096 and -525/16384, and the 64-prime certificates; (7) on all 32 dyadic classes, lambda_4 = N^4 e^(-4 D_K), the depth table, (8)-(9), 34560 psi_6, (10)-(11), (13), (14) <=> (3) on the slice, and (16) with prices 52/20/4 and threshold 3467/1008; the register 21/28 under the frozen rules. 48342cf: TRANSFER (L_n(sqrt-2) = K_(n+2)(sqrt-2), (3/2) log 2, factor (2 sqrt 2)^(+-1) per power, the y^8/x' identity, gain p^(3/4) per power); Brox 11/12; FIBRES 21/32, 3/16 and 1/16 with all counts; SUPPORT (1/16-delta) and (1+1/32-2 delta); Dexter's (5/32-2 delta)H and the exact split minimum on c = B^2+16; the GRID on-line sandwich and fixed-m count; the DIAGONAL criterion with its SL_2(F_5) control."
  open_assumptions: "B486 ruling: both reasons for the 594a818 qualification are discharged, so C29 is a VERIFIED paper implication. Literal genus-two BMY implies h(z) <= (1+eta)(D_K+R_K(z)) + C(d,eta) for every degree cap d and every eta > 0, with a free existential intercept (missing: BMY; no executable modulus). Sharp Mordell => (3) by the direct LineHeightWith path, and Height => (3) by the explicit line (5); each gives sharp Szpiro 6+1/(m+1) (missing: Sharp Mordell, Height). QUALIFIED: the df5697d section 2.3 transfer (6) (needs a written per-step derivation); the dyadic constants of (15) (need a derivation over every number field); the section 4.4 census (needs an independent Graeffe recomputation); the 48342cf GRID off-line limit (needs written interchanges). Open: (14) in general, (15), the depth-four simple-contact estimate; GRID's count is fixed-m only; the density results leave room for a thin exceptional family."
  hunches: "none"
  refuted: "No audited claim REFUTED (0 of 48). Confirmed negative result: an O(1) identification of the determinant degree with Weil height is false (df5697d D7; not asserted upstream, E1). Errata for ACTIVE_ERRATA.md: E2, the unmarked-clause sufficiency rests on the section 2.3 sketch; E3, the GRID O(T log log(10+T)) count holds at fixed m only; E4, the BROX line 62 spend gloss is reversed (the residual is unspent; found after the pin by f2965f2); E5, the per-step constants of (15) are underived. Nits: N1, log(1+sqrt 10) is valid but not sharp; N2, the census is replay-only."
  do_not_redo: "Settled: the two 594a818 reasons (discharged); an O(1) determinant-height identification (false); a printed intercept by scalar transfer of the Ackermann budgets (countermodel); the BROX line 62 gloss (reversed); the resonant 2 pi/T mesh (refuted by 716421e). Kill criteria: IF section 2.3 (6) cannot be written with explicit per-step losses THEN drop the unmarked-clause claim and keep D10 and D11; IF a number field gives a step loss above 5L in (15) THEN re-price (15); IF the Graeffe recomputation disagrees THEN D24 is REFUTED; IF the section 5.5 simple-contact averages fall short of 3467/1008 log p at log U ~ 4 log p THEN that depth-four route is closed for the (12) family."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM — settles the pending B486 promotion (C22 and C29 VERIFIED at paper level, C29 still conditional on BMY) and confirms across families the 48342cf transfer, fibre and support results; no new theorem and no refutation."
  audit_needed: "A written per-step derivation of df5697d section 2.3 (6) and of the dyadic constants in (15); an independent recomputation of the section 4.4 Graeffe certificates; a full write-up of the GRID off-line interchanges."
  next_attack: "Prove the depth-four simple-contact lower bound of df5697d section 5.5 on the prime family of (12): (5/16)<1_(k=1)>_1 + (1/16)<1_(k=1)>_2 >= (512/63 - 13/16 + delta) log p - (31/32) log U. At log U ~ 4 log p it needs 3467/1008 units of log p, against 9/2 available."
  deliverables_sha256:
    report: "attacks/wave-20/opus55_audit_w20_df5697d_and_48342cf_core.md 94d747d3b914fa259931daf54ff039606bf27e96c65b4a0c2713f07f5537c568"
    verifier: "attacks/checks/opus55_audit_w20_df5697d_and_48342cf_core_check.py 3a2a8f868045afe6188b8eb9603420d4c9264687d011d0f5ede450d50c5297d6"
    inbox: "wiki/inbox/*_opus55-w20-audit_df5697d-48342cf-core_*.md 8168826c60ae6caacdfc73af0807bbd9fb87362b801e16c4a09ba062191b14db"
```
