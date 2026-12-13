# Hostile audit of Brox PR #21 IR42–IR46 and of the moving BIG7 family

Wave 20, 13 December 2026 (UTC+7). Auditor: Fable 5.2 on Bedrock (`claude_bedrock_fable`, effort max). This report completes the audit that an interrupted earlier session of the same model started. Gate C: `0/6` as in the brief, which is the strict unconditional counter (Gate D in the ledger since `4abe889`). This audit moves no anchor on either counter.

Audited objects

- Brox `JoseBrox/Absolute-shtukas-reverse-engineering`, branch `research/independent-all-bottlenecks`, notes IR42 to IR46 at `1d7774d6b55f09e513425d81ee9520fd460ae668` (CP-IR44) and `ba5ade056e86b0d117c159c4888463929213df6d` (record through IR46): [IR42](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/ba5ade056e86b0d117c159c4888463929213df6d/research/independent/44-two-modifications.md), [IR43](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/ba5ade056e86b0d117c159c4888463929213df6d/research/independent/45-general-height.md), [IR44](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/ba5ade056e86b0d117c159c4888463929213df6d/research/independent/46-number-fields.md), [IR45](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/ba5ade056e86b0d117c159c4888463929213df6d/research/independent/47-archimedean-discriminant.md), [IR46](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/ba5ade056e86b0d117c159c4888463929213df6d/research/independent/48-first-digit.md).
- The moving BIG7 family of *refresh-1607Z/dexter/REPORT.md* *(private archive)* with its script *check.py* *(private archive)*: $E_m/m=D/(8m+11)+O(1)$ for $m\ge9$, and the depth-three slope $1/139$ at power 16 against the audited $1/3715$.

Deliverables

- This report.
- Verifier [fable52_bedrock_w20_brox_ir42_46_and_moving_big7_audit_check.py](../checks/fable52_bedrock_w20_brox_ir42_46_and_moving_big7_audit_check.py). Final run on the AWS verification host: 15 stages, 338 of 338 checks, 46 of 46 adversarial mutations rejected, exit status 0.
- Wiki inbox entry `wiki/inbox/20261213-045500_fable52-bedrock-w20_brox-ir42-46-moving-big7_5469.md`. The curator moves it to `wiki/archive_inbox/` when it is merged.

## Outcome

1. **IR42 to IR44: no failed equality.** Three hand passes over IR42 §§2–7, IR43 §§1–3 and IR44 §§2–6 found no step that fails. Every formal consequence is a verified implication. The theorems themselves stay QUALIFIED. They rest on one application of Moriwaki's arithmetic Bogomolov–Gieseker inequality to a Hermitian bundle built on a resolved cover, and a paper audit by one reader does not certify that application for a result whose corollary IR43.1 goes beyond every published bound of its kind. Nothing by the author is REFUTED.
2. **Where the surface inequality carries the load.** The internal register already proves an unconditional one-row bound, BS-18. Its height coefficient and that of IR42 (3) differ by exactly $\beta(d-3)/(2d)$ on consecutive labels at the minimal spacing. So for $d\ge3$, $\alpha\ge\beta$ and such labels, IR42 (3) holds unconditionally for every height. The surface inequality says more than the pre-surface bounds only for $d=2$ and for label sets with separated runs. IR43 and IR44 use exactly those.
3. **A sharper form and a sharp constant.** The proof of IR42.1 gives more when the two disks are replaced by disjoint sectors. The gain is $\frac{d-1}{2d}\big(\frac{\alpha^2}{\beta}\log 4\gamma+\beta\log 4(1-\gamma)\big)$ for $0<\gamma<1$. For $d=2$ and antipodal labels an elementary argument gives $\mathcal H\ge-\alpha H/2$ for every triple, with equality on the rows $A+iB=(2+i)^k$, and these rows reject every conformal radius above Koebe's value 4. The refinement has the same conditional status as IR42.1.
4. **The orthogonal complement.** The IR44 metric discounts the mean direction only. On $z_q=((q+1)/q)^2$ the zero-mean row meets the IR44 bound up to $\frac\beta2\log q+O(1)$. A discount exponent above $\beta/2$ on the complement fails there. There is no independent arithmetic control of a second direction in IR44.
5. **The adaptive bound on the split family is vacuous.** On the BIG7 split family IR44 (1) follows from its discriminant term alone, and IR43 is far from its range. No test of the surface inequality is available there.
6. **Moving BIG7: VERIFIED, with explicit constants.** At every admissible box point and every $m\ge9$, $-0.2864<E_m/m-D_G/(8m+11)<0.1003$. The sieve was re-derived; it works exactly for $m\ge9$ with absolute constants. The slope $1/139$ at power 16 is correct. It comes from a smaller box at the same absolute fee $L/8$ as the audited $1/3715$. The family rules out a bounded fee. It does not rule out absolute shortness, which Minkowski forces.
7. **IR45 and IR46** neither repair, tighten nor retract IR42 to IR44. Their finite parts replay and their constants are right. Both theorems stay QUALIFIED because their proofs rest on earlier notes and two 2026 preprints that were not audited here.

## Verdicts

| Statement | Verdict | Tag | Basis |
|---|---|---|---|
| Theorem IR42.1, $\mathcal H\ge-\frac{\alpha}{2\beta}\log d-\frac{\alpha H}{d}-\frac{d-1}{2d}\beta H$ | **QUALIFIED** | `[theorem \| unchecked \| class]` | No failed step (P1). Open gate C1 in §2. Unconditional on two subclasses (P4, P6). |
| Corollary IR42.2, $G\le E+\frac{d+1}{2}\log d+\frac{3H}{2dq}$ | **QUALIFIED** | `[implication \| independent_audit \| class]` | IR42.1 implies it, with the saving $H/(2d^2q)$ (P2). |
| IR42 §8, the sign example | **VERIFIED** | `[theorem \| independent_audit \| instance]` | $\mathcal H=\frac12\log2-\frac13\log6$ recomputed from (2). |
| Lemma IR43.2, the finite criterion (3) | **QUALIFIED** | `[implication \| independent_audit \| class]` | Follows from IR42.1 in the second chart (P2). Pigeonhole and area step are unconditional. |
| Theorem IR43.1, $\log\log c\le(\sqrt{8/3}+\frac12+o(1))\sqrt{W\log W}$ | **QUALIFIED** | `[theorem \| unchecked \| universal]` | IR43.2 and Pasten's Theorem 1.10 imply it (P2). |
| Proposition IR44.2, $\mathcal H\ge-K_0$ | **QUALIFIED** | `[theorem \| unchecked \| class]` | No failed step (P3). Same gate C1. |
| Lemma IR44.3, the counting lemma | **QUALIFIED** | `[implication \| independent_audit \| class]` | Follows from IR44.2 (P3). |
| Theorem IR44.1, the number field bound (1) | **QUALIFIED** | `[theorem \| unchecked \| universal]` | IR44.2 and IR44.3 imply it (P3). Vacuous on the split family (P8). |
| IR44 §6, bound (9) with $\frac43+\frac1{\sqrt6}$ | **QUALIFIED** | `[theorem \| unchecked \| universal]` | Needs all three legs (P3, R6). |
| IR45, the archimedean saving | **QUALIFIED** | `[theorem \| unchecked \| class]` | §2, §3 and the constants $1.512$, $0.473$ verified (P13). §§4–7 and IR37 not re-derived. |
| IR46, density above $1/9000$ of primes with $p\nmid B_{p-5}$ | **QUALIFIED** | `[theorem \| unchecked \| universal]` | Certificate replays (P13). Proof chain open, as in BX-20. |
| Moving BIG7, local structure and index $2R$ | **VERIFIED** | `[theorem \| independent_audit \| class]` | Ten points, six of them fresh (P10). |
| Moving BIG7, $E_m/m=D/(8m+11)+O(1)$ for $m\ge9$ | **VERIFIED** | `[theorem \| independent_audit \| class]` | Explicit window (P11). |
| Moving BIG7, existence for every $m\ge9$ | **VERIFIED** | `[theorem \| independent_audit \| class]` | Sieve re-derived on paper, exponents exact (P12). |
| Moving BIG7, slope $1/139$ against $1/3715$ at power 16 | **VERIFIED** | `[theorem \| independent_audit \| class]` | Same fee, smaller box (P11). |

The verdicts REFUTED of this audit all fall on variants that the sources do not claim. They are listed in §4 with proposed ledger rows.

## Scope, pins and custody

- **Internal repository.** Work started at `5401727`. `HEAD` moved several times during the audit and was `4abe889` when this report was sealed. Between the two commits no cited input changed: `tools/`, `wiki/tools/`, the cited files under `history/external-mining-20261212/` and the four cited sibling reports have identical bytes. Nothing tracked was edited.
- **Brox branch.** The notes, checkpoints and checkers of IR42 to IR46 have identical bytes at `1d7774d` (IR42 to IR44), at `ba5ade0` and at the branch head. Stage A0 checks twelve digests. The head fetched at 19:50Z on 12 December was `3b5ce7a` (CP-IR58). At 20:58Z the public branch pointed to `1c52b09` (CP-IR51), an ancestor of `3b5ce7a`: the seven commits CP-IR52 to CP-IR58 were no longer on the branch. It still pointed there at 21:46Z, when the final run fetched it. Both pins are ancestors of `1c52b09`. No note from IR47 to IR58 cites, repairs or retracts IR42 to IR46, and the README at both heads still says the results await independent review.
- **Reuse.** The interrupted session left an incomplete verifier (609 lines, stages A0 to A7, no driver) and read the two cited theorems from their PDFs: Moriwaki, arXiv alg-geom/9305005v1 (Main Theorem and Lemma 7.1; pages 1–5, 7–8, 10–12, 30–32, 37–39), and Pasten, arXiv 1705.09251v4 (Theorem 1.10). I did not read them again. I read its stages in full, wrote stages A8, A9, B1 to B3, C1, C2 and the driver, and ran everything.
- **Not redone.** The sibling search on small data (IR42 §4 semistability, three intersection numbers, sharpness of $-\alpha H/d$, 8.4 million reduced-basis vectors with no violation) in [the combined report](fable52_bedrock_w20_combined_brox_pr21_rain1_dexter_construction.md). The refutation of `SC3 Hunch 3` at division level 8, $S-T\ge\frac58\log c-O(1)$, and the bound for `JT-14 × BS-03` in [Lane 4 R8](astra63_w20_lane4_r8_jt14_bs03_width_sc3_and_53130.md): rank-two mixed-jet rows over $K_2$ cannot be small IR44 rows. The pre-surface bounds BX-05, BS-12, BS-13, BS-18, BS-20 of *WIDTH.md* *(private archive)*, verified in [Carbon Run 11](carbon_w20_crossfamily_audit_1f62ece_907bba7_388f9bc.md). This audit builds on them.
- **Earlier status.** Every standing summary marked IR42 to IR46 as unaudited: the ledger row `fable_combined_ext`, and item `T4-C10` of [Carbon's cross-family audit](carbon_w20_crossfamily_audit_ee7233d_a7e534a_e6018d0_ec77fdb.md), which blocks every lane that cites them until a dedicated audit of IR42 §5 and of the Pasten input of IR43 exists. This is that audit. The slope $1/(8m+11)$ was provisional ([Carbon Seat 2](carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity.md), with the promotion gate "Independent verification of the squarefree binary/quartic sieve density and dyadic/tame ideal-norm descent on the proposed `8m + 11` parameter box"). The [Wave 21 plan](carbon_w21_pro_fleet_replan_obstructions_and_kills.md) lists both questions as open packets, `W21-6P-14β` and `W21-6P-15β`. No earlier audit of either exists in `attacks/`, `wiki/` or `history/`.

## 1. LOAD-BEARING PROVED

Each entry names the verifier stage that binds it. All stages passed in the final run; counts and mutation outcomes are in the receipts table at the end. Entries P1 to P3, P10 and P13 audit statements of the sources. Entries P4 to P9, P11 and P12 contain derivations made in this audit; they are proved here in full and have not yet been read by a second auditor.

**P1. `[implication | independent_audit | class]` The stated inputs imply IR42 (3).** The inputs are (I1) Lipman's resolution, which turns the normalisation of the blown-up $\mathbb P^1_{\mathbb Z}$ in the Galois closure into a regular projective arithmetic surface, (I2) the Gillet–Soulé calculus of arithmetic Chern characters for smooth Hermitian bundles, with Bott–Chern secondary classes for exact sequences, and (I3) Moriwaki's Main Theorem $\widehat c_2-\frac{r-1}{2r}\widehat c_1^2\ge0$ for a Hermitian bundle of rank $r$ that is semistable on the geometric generic fibre. Every equality between these inputs and (3) was derived again by hand, three times.

| Step | Content | Result | Bound to |
|---|---|---|---|
| E1, §2 (5) | $U=(T-z)/(ac/b)$ is a local equation of the section $B$ at $p\mid a$, at $p\mid c$, and in the pole chart at $p\mid b$, where the orders are $-2v_p(b)+v_p(b)$ | holds | hand |
| E2, §3 (2) | The image ideals of the two quotient maps on the integral model have the valuations $m_p$, exceptional components and wild fibres included. The minimum at $p\nmid ab$ does not depend on the distinguished index | holds | hand |
| E3, §4 | Separation (1) forces semistability on the generic fibre. A destabilising subsheaf is spanned by eigen-monomials of the covering group. Through an axis it pays the full $\alpha+\beta$; otherwise Riemann–Roch gives $\deg V_0+rm\le0$ | holds, and (1) is needed (A7) | hand, A7 |
| E4, §5 (7) | Pair bundle $M=E\times_{L\vert_J}L$ with Gram matrix $h\begin{pmatrix}1&-k\\-k&1\end{pmatrix}$ and $h(1-k^2)=1$. The swap is a holomorphic isometry exchanging the two sublines, so both second fundamental forms have pointwise norm $h\vert\bar\partial k\vert^2$ and the two Bott–Chern representatives cancel. $k$ is smooth because the cutoff enters as $\chi^2$ | holds | A1 |
| E5, §6 (8) | $l_1\cdot D=\frac\alpha2\log d$, $l_2\cdot F=\beta\mathcal H$, $D\cdot F=\alpha\beta H$, $D^2\to0$, $F^2\to-\beta^2H$; the normal frame at $z$ has norm $(ac/b)/\vert z\vert=c$ | holds | hand, A2 |
| E6, §7 | $\widehat c_1=-D-F$, $\widehat{\mathrm{ch}}_2=-l_1D-l_2F+\frac12(D^2+F^2)$, and $\frac1{2d}\widehat c_1^2-\widehat{\mathrm{ch}}_2\ge0$ is (3) | holds | A2 |

Stage A1 checks E4 numerically: the Gram entries in 200 exact cases, the two norms $\vert A_1\vert^2=\vert A_2\vert^2=h\vert\bar\partial k\vert^2$ at 60 points with relative error $2.1\cdot10^{-10}$, and the bounded limit $\rho/4$ at the divisor. A non-holomorphic unitary twist and a non-flat metric on the line factor both destroy the equality. Stage A2 checks E6 over the rationals; the opposite sign of $D\cdot F/d$ is rejected. The request was a proved inequality or the first failed equality. There is no failed equality. The inequality is proved from (I1) to (I3); what a paper audit cannot settle about their use is gate C1 in §2.

**P2. `[implication | independent_audit | class]` IR42.1 implies IR42.2, IR43.2 and, with Pasten's Theorem 1.10, IR43.1.**

- *IR42.2.* With $\alpha=1/q$, $\beta=1/(dq)$ and $\mathcal H\le\frac12\log d-G+E$, (3) gives $G\le E+\frac{d+1}2\log d+\big(\frac{3}{2dq}-\frac1{2d^2q}\big)H$. Stage A2; the coefficient $1/(dq)$ in place of $3/(2dq)$ is rejected.
- *IR43 §1.* With modulus leg $n$ the disks of radii $1/2$ and $\vert z\vert/4$ are disjoint for $z\ge2$, the normal norms are $2$ and $4n$, and the intersection numbers $(-\log2,\ \log n,\ -\log n-\log4)$ give $K$ exactly. Stage A2.
- *Lemma IR43.2.* Labels in $[0,1/(2M)]$, $M^{m(u)}$ boxes, residues of $\rho w_j$ modulo $Q$, and $\mathcal H\le\frac12\log d-G+(W_x+W_y)/M$ were checked line by line. The area step is $\inf_u(u+m(u)\log M)\le\sqrt{2P_{xy}\log M}$. Stage A8 confirms it on 4,000 random exponent sets (largest ratio $0.895$). The staircase $e_i=M^i$ reaches ratio $0.988$, and the inequality without the factor 2 fails on it.
- *IR43 §3.* The optimisation (5) to (7) and the constant $\sqrt{8/3}+\frac12=2.13299\ldots$ follow from Pasten's bound in the form $P_{abc}\le(\frac83+\varepsilon)W+O_\varepsilon(1)$. Stage A8.
- The cited December 2026 preprint on common residues supplies the idea only. IR43.2 is proved in the note itself and I did not read the preprint.

**P3. `[implication | independent_audit | class]` The same inputs imply IR44.2; IR44.2 implies IR44.3, IR44.1 and (9).**

- *The overlapping-disk metric.* At a close embedding, $\vert z_\sigma-1\vert\le\frac12$, the radii are $R_1=1$ and $R_z=\vert1-z_\sigma\vert/2$. The second disk lies where the first metric is harmonic. Over the first disk each component carries one root of unity $\xi\in\mu_N$, and the row constant is the same when the component is not a disk. The frame $(T-1)^\alpha$ is flat on the second disk. This yields $P_\sigma^2=\sum_i\vert v_i-v_*\vert^2+d\,\delta_\sigma^2\vert v_*\vert^2$ with $\delta_\sigma=e^{-\alpha J_\sigma}$. Stage A3 checks the identity for the metric $I-(1-\delta)uu^*$ in 400 exact cases; a discount in every direction is rejected.
- *Intersections.* $D_1^2\ge-\log8$, $D_1\cdot F_z=A=B+J$, and $F_z^2=-B+\frac1D\sum_\sigma\log(R_z/\vert z_\sigma\vert)\ge-A-\log8$ by the product formula. They give $K_0$ of (3). Stage A2.
- *Lemma IR44.3.* Covolume $2^{-r_2}\sqrt{\vert\mathrm{disc}\vert}\,N I_j$, the body of half radius, at most $8^De^{D\alpha J}$ cells, the norm contradiction for $G>\log2$, $P_\sigma\le2\sqrt d\,C$ and the cancellation of the cell cost were checked line by line.
- *IR44 §5.* The choices $d=\lceil\sqrt U\rceil$, $M=\lceil\ell\rceil$, $T=10U$ and the count $\vert S\vert\le\frac W\ell(1+O(\frac{\log\ell}\ell))$ give (1). For empty $S$ the bound has the shape of known bounds for exceptional units; there is no conflict.
- *IR44 §6.* The bound for one leg is $\sqrt{P_{xy}\log W}+\sqrt{\frac12W_n\log W}+O(\sqrt W)$. Stage A8 confirms on a simplex grid that the worst case of the best of three legs is $\frac43+\frac1{\sqrt6}=1.74158\ldots$, and that two legs give only $\sqrt{8/3}+\frac12$.

**P4. `[implication | unchecked | class]` Where (3) exceeds the pre-surface bounds.** In the setting of IR42, $h(z)\le H$, and the register gives without any surface theory $\mathcal H\ge-\alpha H$ (*BX-05* *(private archive)*) and $\mathcal H\ge-g_2H-\frac12\log(2+g_2^2/d)$ (*BS-18* *(private archive)*), where $g_2$ is the second largest circular gap of the labels. Since $g_2\ge(\alpha+\beta)/d$,
$$
\Big[\frac\alpha d+\frac{d-1}{2d}\beta\Big]-\frac{\alpha+\beta}{d}=\frac{\beta(d-3)}{2d}.
$$
Consequences:

- For $d\ge3$, $\alpha\ge\beta$, $\alpha+\beta\le1$ and consecutive labels $\theta_i=\theta_0+i(\alpha+\beta)/d$, BS-18 implies (3) for every $H\ge0$. On this class IR42.1 is unconditional. Stage A9 checks the difference of the two right sides on a grid ($d\le40$; smallest value $0.1936$).
- For large $H$, (3) is stronger than both pre-surface bounds exactly when $\frac\alpha d+\frac{d-1}{2d}\beta<\min(\alpha,g_2)$. This always holds for $d=2$ with $\beta<2\alpha$. For $d\ge3$ it needs a second gap above the minimal spacing, that is, separated runs of labels. Example: labels $(0,\frac1{12},\frac12)$, $\alpha=\frac15$, $\beta=\frac1{20}$, $H=50$ give $-6.36$ from (3) against $-10$ and $-21.2$.
- IR43.2 and IR44.3 select $d$ entries of one residue class, whose labels are an arbitrary subset of the grid. So they use (3) on separated runs. This is the open point of WIDTH.md §2 ("no occupation estimate on arbitrarily separated retained labels"), now with the exact coefficient.

**P5. `[implication | unchecked | class]` Sector refinement.** Let $\Omega_1\ni1$ and $\Omega_z\ni z$ be disjoint simply connected domains that omit $0$ and $\infty$ and are symmetric under complex conjugation, with conformal radii $r_1$ at $1$ and $r_z'\vert z\vert$ at $z$. The proof of P1 with the Riemann maps of $\Omega_1,\Omega_z$ in place of $T-1$ and $(T-z)/z$ changes only two intersection numbers, $D^2\to\alpha^2\log r_1$ and $F^2\to-\beta^2(H-\log r_z')$. Hence, under the inputs of P1,
$$
\mathcal H\ \ge\ -\frac{\alpha}{2\beta}\log d-\frac{\alpha H}{d}-\frac{d-1}{2d}\beta H
+\frac{d-1}{2d}\Big(\frac{\alpha^2}{\beta}\log r_1+\beta\log r_z'\Big).
$$
The sectors $\vert\arg T\vert<\pi\gamma$ and $\vert\arg(-T)\vert<\pi(1-\gamma)$ have $r_1=4\gamma$ and $r_z'=4(1-\gamma)$. The disks of IR42 are $r_1=r_z'=1$; the half planes already gain $\frac{d-1}{2d}(\frac{\alpha^2}\beta+\beta)\log2$. Stage A2 checks the algebra and stage A4 the inequality on 43,680 parameter points of scanned minima (smallest margin $0.284$).

**P6. `[theorem | unchecked | class]` Exact bound for $d=2$ at antipodal labels, and sharpness of Koebe's constant.** Let $d=2$ with labels $(0,\frac12)$, any coprime positive $a,b$ and any $0<\alpha\le1$. Scale a row to integers $(X,Y)$ and put $Q=aX^2+bY^2$, so that $P^2=Q/a$. Then $v_p(Q)\ge2m_p+v_p(a)$ at $p\mid a$, $v_p(Q)\ge2m_p$ at $p\mid b$ and at $p\nmid abc$, and $v_p(Q)\ge2m_p-\alpha v_p(c)$ at $p\mid c$, the last because $Q=cX^2+b(Y-X)(Y+X)$. The product formula for $Q$ gives
$$
\mathcal H\ \ge\ -\frac{\alpha H}{2}\quad\text{for every row.}
$$
Equality holds for the row $(b,-a)$ at $\alpha=1$, for every triple, and for $a=A^2$, $b=B^2$, $A+iB=(2+i)^k$ at $\alpha=j/k$. So IR42.1 holds unconditionally for $d=2$ at antipodal labels, with a bound that is stronger than (3), BX-05 and BS-18 there, and its leading term $-\alpha H/d$ is attained. Stage A4 covers squares (712,712 rows, 77 equality cases, literal (2) at $k=6$). Stage A9 covers eleven further pairs (69,608 rows, smallest margin $0$); the local inequality without $\alpha v_p(c)$ and the bound shifted by $0.05$ are rejected.

At the sharp row with $\alpha=\frac{k-1}k$, $\beta=\frac1k$, the refinement P5 with any fixed $r_z'>0$ is violated as soon as $r_1>4+o(1)$. With $r_z'=10^{-6}$ the largest admissible values of $r_1$ are $4.2796$, $4.1294$, $4.0121$, $4.0030$ for $k=50,100,1000,4000$, and $r_1=4$ passes. Koebe's theorem allows no conformal radius above 4 for a domain around 1 that omits 0, so the arithmetic rows reach the geometric limit exactly. For $d=2$ the cost $\frac{\alpha}{2\beta}\log2$ of IR42 is cancelled, up to the factor $\alpha$, by the gain $\frac{\alpha^2}{2\beta}\log2$ of the slit plane. At $k=50$ the refined bound is within $0.78$ of the true value, where the bound with disks is $17.4$ away. Stage A4.

**P7. `[theorem | unchecked | class]` Only the mean direction is discounted.** Over $\mathbb Q$ take $z_q=((q+1)/q)^2$, $d=2$, labels $(0,\frac12)$ and the zero-mean row $(1,-(q+1)/q)$. Then $\mathcal H=\frac12\log2-\alpha\log(2q+1)$, $B=\log(2q+1)$, $A=B+J=2\log q$, and the margin in IR44 (3) is $\frac\beta2\log q+O(1)$ (spread below $0.53$; smallest margin $1.22$ on 7,980 rows of the family). So a discount $e^{-\alpha_cJ_\sigma}$ on the complement contradicts (3) on this family as soon as $\alpha_c>\beta/2$. With $\alpha=\beta=\frac12$ the full discount $\alpha_c=\alpha$ is violated at $q=10^3$, $\alpha_c=0.4$ at $q=10^4$, and $\alpha_c=0.2$ survives to $q=10^{12}$. Stage A5. This agrees with BX-11 and BS-11 of the register and with *lead/IR44.md* *(private archive)* §4. The centred frame estimate of *FRAME.md* *(private archive)* measures anisotropy of a given frame. It gives no arithmetic bound for a second direction.

**P8. `[theorem | unchecked | finite_test]` IR43 and IR44 are vacuous on the BIG7 split family.** For the four points of check.py, $F=\mathbb Q(\sqrt{-ac})$, $u=(b+2\omega)/H$ and $z=1-u^4$ satisfy $\vert u\vert=1$ and $\vert1-z\vert=1$, so no place is close and $J=0$. Then $\log h(z)$ is $3.70,\ 3.92,\ 4.15,\ 4.80$ against $\frac12\log\vert\mathrm{disc}\,F\vert=20.13,\ 24.96,\ 31.40,\ 60.37$: IR44 (1) follows from its first term. On the rational triple $a+b=c$ with squarefree legs, $\log\log c=2.98$ to $4.09$ against a main term of $32.7$ to $64.9$ in IR43.1. The adaptive bound of *lead/SURFACE.md* *(private archive)* §1.1 is in its trivial branch there. Stage A6.

**P9. `[theorem | unchecked | universal]` Testability threshold for IR43 (3).** A violation of the finite criterion needs $t=\alpha H_n>t_{\min}(d,\rho)=\frac{d\log d}{2(d-1)}\cdot\frac{1+1/\rho}{1-\rho/2}$ with $\rho=\beta/\alpha$, and $\alpha+\beta<e^{-B_0}/(4M)$. Minimising $Me^{W_{xy}/M}$ over $M$ gives
$$
\log n\ >\ C\,\log\operatorname{rad}(xy),\qquad C=\min_{d,\rho}4e(1+\rho)\,t_{\min}e^{t_{\min}}=633.62\quad(d=2,\ \rho=0.66,\ t_{\min}=2.602).
$$
No known triple is near this range. On six of the best known triples, both charts, 887,520 parameter points, the hypothesis holds at 150,668 and the smallest slack is $10.58$. Stage A8. A numerical refutation or confirmation of IR43.1 is therefore out of reach.

**P10. `[theorem | independent_audit | class]` Moving BIG7, local structure, both projections.** An independent GP port of check.py ran on its four points and on six fresh admissible points found by search, $(m,h)=(4,5),(9,5),(13,5),(9,9),(16,5),(24,5)$. At each point: 19 field identities; $\vert\mathrm{disc}\,K\vert=2^{11}(ac/2)^3b^2$ and $K$ totally complex; one dyadic prime with $(e,f,d_K,l,v(d))=(4,1,11,43,0)$; an Eisenstein equation $x^8-\gamma$ with discriminant order 191; every odd row as in the table of §2 with integral $S$; residual $n+mS\ge0$ vanishing off 5; index of $x_*$ equal to $2R$; $K(\sqrt{-2})/K$ unramified at all finite primes, so $D_{F_3}=D_G$ on the plus branch; $D_G$ from the local rows equal to the closed form; channel charges $j=1,\ldots,7$ above $mL/8$ after division by 4. At three points `rnfdisc` confirms $\mathrm{disc}\,G=2^{191}(ac/2)^{31}b^{30}\operatorname{rad}(H)^{20}T^4$ globally. Stage B1, 198 checks. Seven mutants are rejected: three sign changes in the identities, different exponent 190, $S=-2$ at the pole over $T$, $5^{R-1}$ in $x_*$, and the conjugate of $\eta$.

**P11. `[theorem | unchecked | class]` Moving BIG7, explicit two-sided bound.** At every admissible point and every $m$,
$$
\frac L8-\kappa-\frac{\log2}{2m}\ \le\ \frac{E_m}{m}\ \le\ \frac L8+\kappa+\frac{r_2\log2}{32m},\qquad
\kappa=\tfrac12\Big\vert\log\frac{w_+}{w_-}\Big\vert\le0.10026,\quad r_2=234m-32\lfloor117m/16\rfloor\in[0,31].
$$
Here $w_\pm$ are the weights of the two complex places of $K$ over the place of $F$; the supremum of $\kappa$ over $b/H\in[\frac14,\frac49]$ is $0.100250$ at $b/H=0.25882$. The upper bound is the witness $x_*$. The lower bound is the two projections: channels $j\ne0$ cost at least $\frac{mL}8+0.96$, the trace and the involution cost a factor $e^{2m\kappa}$, and the class bound in the quadratic field costs $\frac12\log2$. The discriminant is $D_G=(m+\frac{11}8)L+c_0$ with
$$
c_0=\big(16+\tfrac{98}{32}\big)\log2+4\log\frac HU+\tfrac{31}{32}\log(1-r^2)+\tfrac{15}{16}\log r+\tfrac18\log(1+32r^2-32r^4),\quad r=\frac bH,
$$
increasing in $H/U$ and $b/U$, with range $[11.0965,\ 12.2473]$ on the box. Therefore, for all $m\ge9$ and the whole box,
$$
-0.2864\ <\ \frac{E_m}{m}-\frac{D_G}{8m+11}\ <\ 0.1003 .
$$
The lower edge is extremal at $m=9$ (pointwise $-0.2836$); the upper edge is the limit $m\to\infty$. Stage B2. At power 16 this is the slope $1/139$. The audited family of `05dcca4` §3.3 has $D=(29m+\frac38)L$ and the same fee $E_m/m=\frac L8+O(1)$, which is $1/(232m+3)$ and $1/3715$ at power 16. The new family improves the relative slope by the factor $3715/139=26.7$ by shrinking the box, and leaves the absolute fee unchanged. Stage B3.

**P12. `[theorem | independent_audit | class]` Moving BIG7, existence for every $m\ge9$.** The box has $\asymp U^\sigma$ pairs, $\sigma=2-\frac4{m+2}$. I derived §4 of the report again. Small primes: every local density is positive and the excluded proportion is $O(p^{-2})$; all failures of coprimality reduce to $p\mid\gcd(X,b)$. Squares in $X,a,b,c$ and in $T$ for fixed $X$ need $\sigma>\frac32$. Medium primes $U^{1/4}<p\le U^\tau$: the slopes are separated by $5^hp^2/U^2$, at cost $O(U^\tau+U^{\sigma-1/4})$. Large primes: $T=kp^2$ with $k\ll U^{4-2\tau}$, an auxiliary prime $q\asymp U^\delta$, at most $2q$ residue disks in two charts, and a determinant in $2j$ monomials whose size exponent $(j^2-j+1)\sigma+2(j-1)$ is beaten by the divisibility $\delta j(2j-1)$; the eliminant $kA^2-TB^2$ is nonzero of degree at most $2j$. With $\delta=\frac\sigma2+\frac1{50}$ and $\tau=\frac{4+\delta}3$ the exceptional set is $O_j(U^\tau)$, and
$$
\tau<\sigma\iff\sigma>\tfrac{201}{125}\iff m\ge9,\qquad \sigma-\tau=\tfrac{13}{550}\ (m=9),\ \to\tfrac{49}{150}.
$$
Degree $j=30$ works for every $m\ge9$, so all constants are absolute. At $m=8$ one has $\sigma=\frac85$ and no $\delta>\sigma/2$ works; $\delta>\sigma/2$ is forced by the determinant. Stage B3 checks every exponent for $m\le5000$ exactly and rejects $m=8$ and $j=20$. The only quoted tool is the standard $q$-adic determinant lemma. A sample of 1,200 pairs in the box $(9,5)$ has 325 admissible pairs, 18 of them with $T$ prime (stage B1).

**P13. `[theorem | independent_audit | finite_test]` IR45 and IR46, finite parts.** IR45 §2: (A5) implies (A6), checked on 40 configurations. §3: the Taylor coefficients $-4c,\ 30\zeta(3),\ -64c^2,\ 750\zeta(5),\ -\frac{26432}{35}c^3$, the residue matrix $K_3$, $\det K_3$ and its discriminant $6144c^4(r^2-51072c^5)$, four distinct simple roots. The gains $0.386355,\ 0.016884,\ 1.110696$ at $(1,\frac34)$ and $0.119522,\ 0.027148,\ 0.326846$ at $(\frac34,\frac12)$ were recomputed; their sums $1.5139$ and $0.4735$ exceed the certified $1.512$ and $0.473$. Stage C1. IR46: the three pinned scripts replay with the recorded output (total lower bound $0.0188911$); the arithmetic of §7 gives the density $\frac{1889/100000}{(23/4)(147/5)}=1.1174\cdot10^{-4}>\frac1{9000}$ and the endpoint $\frac4{147}$; the congruences $\sum_{0<i<j<p}i^{-1}j^{-4}\equiv B_{p-5}$ and the two moment sums hold for $11\le p\le199$; among the 3,241 primes $11\le p\le30000$ only $p=37$ divides $B_{p-5}$. Stage C2. Five mutants are rejected, among them a truncated weight vector in the upstream script and the claim of density above $1/8900$.

**P14. `[theorem | unchecked | instance]` Walls and decoys.** The no-go results `N1–N3` of the ledger (row `62b18b3`) concern arguments that would give the sign of abc. IR42 to IR44 claim bounds for $\log\log c$ only and use none of the three mechanisms. The unimodular diagonal decoy of the BIG7 audit (row `W20-BIG7`: volume and duality alone do not give repulsion) corresponds to dropping separation. With equal labels the all-ones row has $\mathcal H=\frac12\log2-\alpha\log c$, far below (3). IR42 §4 uses (1) essentially, and with the admissible gap $\frac12$ the same data satisfy (3). Stage A7; the two decoys without separation are rejected.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**C1. IR42.1 and IR44.2 as theorems, and with them IR42.2, IR43.1, IR43.2, IR44.1, IR44.3, (9) and the refinement P5.** The proof leaves published statements at three places. Each was checked here and found consistent; none has a second derivation.

- (a) *E3.* Semistability of the modified bundle on the geometric generic fibre of the cover, from the separation (1). This is where the constant $(\alpha+\beta)/d$ enters.
- (b) *E4 on the integral model.* The smooth metric on the modification and identity (7) as an identity of arithmetic Chern characters on the regular model, with the vertical components of the resolution and the wild fibres.
- (c) *The hypotheses of Moriwaki's theorem on the resolved cover.* Regularity, projectivity over the integers of the constant field and connectedness of the geometric generic fibre are asserted in IR42 §2. They were read against the statement pages of the paper only.

Smallest gate for promotion: an independent line-by-line derivation of (a) and (b) by another model family or by a specialist in Arakelov geometry, with (c) read against the full text. Why one careful reading is not enough: IR43.1 would replace the best cited order $W/\log W$ for $\log\log c$ by $\sqrt{W\log W}$, and no finite computation can support or refute it. Known triples are far outside the range (P9), the split family is vacuous (P8), and where the inequality can be tested at large height it is already implied by elementary bounds (P4, P6).

**C2. IR45, the main theorem.** §§4–7 (columns with a common holomorphic extension, finite roots, the exterior Cauchy integral, mixed minors) and the input IR37 were not derived again. Gate: an audit of IR37 and of §§4–7.

**C3. IR46, the density theorem.** The proof uses IR37, IR33, IR26, CB62b and two 2026 preprints. Only the certificate and the arithmetic of §7 are verified. Gate: the items of BX-20 in the register (complementary minors, the shortened slit estimate, signed poles, nonnegative flow coefficients). A positive proportion of primes with $p\nmid B_{p-5}$ would be a new theorem; treat it as a claim.

**C4. Numeric constants.** The supremum $0.100250$ of $\kappa$ is a maximum over a grid of 20,001 values of $b/H$ in floating point, and the range of $c_0$ over a grid of $161^2$ box points. The statement $E_m/m=D/(8m+11)+O(1)$ needs only that $\kappa$ and $c_0$ are bounded, which is clear. The decimals of the window $(-0.2864,\ 0.1003)$ are numerical. The density sample of P12 (325 of 1,200) is evidence, and the proof does not use it.

**C5. Sources read by the interrupted session.** The statements of Moriwaki's Main Theorem and Lemma 7.1 and of Pasten's Theorem 1.10 were taken from that session's record of the PDFs.

## 3. HUNCHES & UNEXPLORED BRIDGES

**U1. A function-field replica as an exact test of the mechanism.** Over $k(s)$ with $k$ finite, the same two modifications on a cover of $\mathbb P^1$ live on a smooth projective surface, where Bogomolov's inequality (with Langer's correction in positive characteristic) plays the part of Moriwaki's theorem and every successive minimum of a $k[s]$-lattice is computable exactly. Agreement on separated runs would support E3 and E4. A violation would locate the failing step. Not attempted.

**U2. An elementary proof for $d=2$ at every gap (half-proof).** For labels $(0,r/n)$ the form $R=x^n-\varepsilon y^nz^{-r}$ is rational and plays the part of $Q$ in P6. A first estimate at $p\mid c$ loses $(n-1)\alpha v_p(c)$ and would give $\mathcal H\ge-\frac{n-1}n\alpha H-O(1)$, which reaches the value $-\alpha H/2$ only for $n=2$. The primes of $ab$ and the archimedean factor were not checked. If another auxiliary form gave $-\alpha H/2$ for every gap, IR42.1 would be elementary for $d=2$.

**U3. The test that matters is on separated runs.** By P4 the only label sets where (3) says something new for $d\ge3$ have a second gap above $\frac\alpha d+\frac{d-1}{2d}\beta$. A targeted search there, for instance $c=5^k$ or $c=2^k$ with labels $(0,\frac1{12},\frac12)$ and exact lattice reduction for $k$ up to a few hundred, is the cheapest attack on (3) and on P5. Whether the sibling's 1,062 cases contain such label sets at high prime powers is not recorded.

**U4. Why does the cost $\log d$ cancel only at $d=2$?** The gain of the slit plane is $\frac{d-1}{2d}\frac{\alpha^2}\beta\log4$ against the cost $\frac{\alpha}{2\beta}\log d$, a ratio $\alpha\frac{(d-1)\log4}{d\log d}$: $\alpha$, $0.84\alpha$, $0.75\alpha$ for $d=2,3,4$. A metric on the first quotient adapted to the $d$ labels might recover the rest. Unexplored.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

No statement of IR42 to IR46 and no statement of the moving BIG7 report is refuted. The entries below are variants, repairs or readings that someone might try. Each is false, with its exact scope.

| # | Variant | Counterexample or obstruction | Scope | Stage |
|---|---|---|---|---|
| R1 | The close-disk discount of IR44 applies to every direction | $z_q=((q+1)/q)^2$, row $(1,-(q+1)/q)$, $\alpha=\beta=\frac12$: (3) violated at $q=10^3$ | Any $d$; agrees with BX-11 | A3, A5 |
| R2 | A discount $e^{-\alpha_cJ_\sigma}$ on the complement with $\alpha_c>\beta/2$ | Same rows: margin is $\frac\beta2\log q+O(1)$; $\alpha_c=0.4$ violated at $q=10^4$ | The family $z_q$; $\alpha_c\le\beta/2$ is not excluded | A5 |
| R3 | P5 with a conformal radius $r_1>4$ | Sharp rows $A+iB=(2+i)^k$: $r_1=4.5,\ 4.2,\ 4.02,\ 4.004$ fail at $k=50,\ 100,\ 1000,\ 4000$ | $d=2$; Koebe's constant is sharp | A4 |
| R4 | IR42 (3) without the separation (1) | Labels $(0,0)$ or gap $\frac1{16}<\frac{\alpha+\beta}d$, row $(1,1)$: $\mathcal H=\frac12\log2-\alpha\log c$ | Separation is necessary | A7 |
| R5 | IR44 (1) or the adaptive bound tests the surface inequality on the BIG7 split family | $\log h(z)\le4.80$ against $\frac12\log\vert\mathrm{disc}\vert\ge20.1$ | The four points of check.py; any box point has the same shape | A6 |
| R6 | Two legs already give $\frac43+\frac1{\sqrt6}$ in (9) | Worst case of two legs is $\sqrt{8/3}+\frac12$, larger by $0.391$ | The optimisation of IR44 §6 | A8 |
| R7 | BS-18 or BX-05 alone replace (3) in IR43 and IR44 | Labels $(0,\frac1{12},\frac12)$, $\alpha=\frac15$, $\beta=\frac1{20}$, $H=50$: $-10$ against $-6.36$ | Separated runs; on consecutive labels they do replace it (P4) | A9 |
| R8 | The two places of $K$ carry equal weight, so the $O(1)$ is $o(1)$ | $\kappa$ reaches $0.1002$; $c_0$ varies by $1.15$ over the box | The method of P11; the true $E_m$ is not computed | B2 |
| R9 | The slope $1/(8m+11)$ contradicts the ceiling $1/(2m)$, or $E_m/(mD)$ stays above a positive constant | $\frac1{8m+11}<\frac1{2m}$ for all $m$; $E_m/(mD)\to\frac1{8m+11}\to0$ | All $m\ge1$ | B3 |
| R10 | The moving family rules out absolute shortness | $\log\lambda_m\le-315.7,\ -537.1,\ -922.8,\ -1772.6$ at the four points; $\log\lambda_m=-\frac{m(2m+1)}4L+O(m)$ | It rules out a bounded fee $E_m$ only | B2, B3 |
| R11 | The sieve of §4 covers $m=8$ | $\sigma=\frac85$ and $\tau\ge\sigma$ for every $\delta>\sigma/2$ | The method; points for small $m$ exist by search, e.g. $(m,h,X,b)=(4,5,71,62609)$ | B3, B1 |

Proposed rows for `ACTIVE_ERRATA.md` (not applied; this audit edits no tracked file):

| Source Commit | Claim / Formula | Verdict | Verified Replacement / Required Guard | Audited In |
|---|---|---|---|---|
| `brox_ba5ade0` | Brox `IR42–IR46` (`IR42.1`, `IR42.2`, `IR43.1`, `IR43.2`, `IR44.1–IR44.3`, `(9)`, `IR45`, `IR46`), recorded as UNAUDITED in row `fable_combined_ext` | **QUALIFIED (`0` failed equalities, `0R` on author claims)** | Every step of `IR42 §§2–7`, `IR43 §§1–3`, `IR44 §§2–6` re-derived; all implications verified. The theorems stay conditional on gate `C1`: a second derivation of `§4` semistability and of the `§5` modification formula on the integral model, and Moriwaki's hypotheses on the resolved cover. This is the dedicated audit that Carbon `T4-C10` asks for; its block becomes a citation rule. Do **not** cite `IR43.1` ($\log\log c\ll\sqrt{W\log W}$), `IR44.1` or `(9)` as theorems. **Unconditional:** $d=2$, labels $(0,\frac12)$: $\mathcal H\ge-\alpha H/2$, sharp; $d\ge3$, $\alpha\ge\beta$, consecutive minimal labels: `(3)` follows from `BS-18`. `IR45 §§2–3` and constants verified; `IR46` certificate replay verified; both theorems await their upstream chain (`BX-20`). `IR45–IR46` do not repair or retract `IR42–IR44`. | `fable52_bedrock_w20_brox_ir42_46_and_moving_big7_audit` (`§§1–2`) |
| `refresh-1607Z/dexter` | Moving `BIG7` slope $E_m/m=D/(8m+11)+O(1)$, $m\ge9$ (`1/139` at power `16`), recorded as provisional | **VERIFIED / PROMOTED (`independent_audit`)** | $-0.2864<E_m/m-D_G/(8m+11)<0.1003$ for all $m\ge9$ on the whole box; $D_G=(m+\frac{11}8)L+c_0$, $c_0\in[11.0965,12.2473]$. Sieve re-derived: works exactly for $m\ge9$ (margin $\frac{13}{550}$ at $m=9$, determinant degree `30`). Ten points, six fresh; global `rnfdisc` at three. **Guard:** same absolute fee $L/8$ as `1/3715` on a smaller box; $E_m/(mD)\to\frac1{8m+11}<\frac1{2m}$; does **not** rule out absolute shortness ($\log\lambda_m=-\frac{m(2m+1)}4L+O(m)<0$). | same (`§1 P10–P12`) |
| `fable_brox_ir42_46` | Discount in the `IR44` metric in every direction, or on the complement above exponent $\beta/2$; conformal radius above `4` in the sector form; `IR42 (3)` without separation `(1)`; `IR44 (1)` as a test on the `BIG7` split family; two legs giving $\frac43+\frac1{\sqrt6}$; `BS-18` alone replacing `(3)` on separated runs; sieve at $m=8$ | **REFUTED (variants; `46/46` muts)** | Only the mean direction contracts (`BX-11`, `BS-11` stand; threshold $\beta/2$ on $z_q=((q+1)/q)^2$). Koebe's `4` is sharp on $A+iB=(2+i)^k$. The all-ones row needs separation. On the split family `IR44 (1)` follows from $\frac12\log\vert\mathrm{disc}\vert$. `(9)` needs three legs. The surface inequality carries load only for $d=2$ and separated runs; coefficient gap $\beta(d-3)/(2d)$. | same (`§4`) |

## 5. DO-NOT-REDO & KILL CRITERIA

Settled, do not repeat:

- A further hand pass over IR42 to IR44 by the same model family. Three were made; a fourth adds nothing. The open gate needs a different reader.
- The GP port at the ten points, the exponent table of the sieve, and the replay of the IR45 and IR46 certificates.
- Any search for violations of (3) on consecutive minimal labels with $d\ge3$, $\alpha\ge\beta$, or for $d=2$ at labels $(0,\frac12)$. Elementary bounds imply (3) there.

Kill criteria:

- `IF` a test of IR42 (3) uses $d\ge3$, $\alpha\ge\beta$ and a label set with $g_2\le\frac\alpha d+\frac{d-1}{2d}\beta$, or $d=2$ with gap $\frac12$, `THEN` stop: it cannot fail.
- `IF` a triple has $\log n\le633\log\operatorname{rad}(xy)$ on the chosen modulus leg, `THEN` it cannot violate IR43 (3); stop the numerical test.
- `IF` an argument discounts a second direction at a close place, or the complement with exponent above $\beta/2$, `THEN` reject it (R1, R2).
- `IF` a lane takes from IR42 to IR44 a bound on the orthogonal complement of the mean direction, as lane `C2B-2` of [Carbon Seat 3](carbon_w20_seat3_birch_stevens_dedekind_c2b_bridge.md) and packet `W21-6P-14β` propose to do, `THEN` stop: the IR44 metric leaves the complement undiscounted (P7).
- `IF` a downstream lane cites IR43.1, IR44.1 or (9) as a theorem, `THEN` stop and cite it as conditional on gate C1.
- `IF` the slope $1/139$ is read as a larger fee than $1/3715$, or the moving family as evidence against absolute shortness, `THEN` reject (P11, R10).
- `IF` the moving box is used with $m\le8$, `THEN` the sieve supplies no points; find them by search.
- `IF` a second auditor finds a failed equality in E3 or E4, `THEN` IR42.1, IR43.1, IR44.1, (9) and P5 fall together, while P4 and P6 to P12 stand: they do not use the surface inequality.

## 6. Verifier and run receipts

The verifier needs the Python standard library, `gp -q` (PARI/GP 2.13 or later) and `git`. A bare clone of the Brox repository is needed for stage A0 and for the replay in stage C2. Every stage writes one JSON receipt and is skipped on a rerun when the receipt carries the digest of the script.

```
python3 -B attacks/checks/fable52_bedrock_w20_brox_ir42_46_and_moving_big7_audit_check.py \
    --ckpt DIR --brox-repo BARE_CLONE \
    --brox-head refs/remotes/origin/research/independent-all-bottlenecks
```

Final run: AWS verification host (Linux x86_64, Python 3.12.3, GP 2.15.4), fresh directory `w20_fable_bedrock_brox_ir42_46_verify`, checkpoint `run_full5`, finished 2026-12-12T21:48:25Z. Output: `TOTAL PASS: 15 stages, checks 338/338, mutations rejected 46/46`, script digest `5469aaa8…`, `EXIT 0`. The summary receipt `SUMMARY_full.json` has SHA-256 `6edc706256ffc3d75c94b8ba786996545e27215014c488cdb41507c2ad273ab4`.

| Stage | Subject | Checks | Mutants rejected | Seconds |
|---|---|---:|---:|---:|
| A0 | Custody: twelve digests at both pins, no difference to the branch head `1c52b09` | 13/13 | 1/1 | 0.02 |
| A1 | Pair metric and the two second fundamental forms | 4/4 | 2/2 | 0.01 |
| A2 | Chern algebra; $K$, $K_0$, sector form; Corollary IR42.2 | 3/3 | 2/2 | 0.03 |
| A3 | $P_\sigma^2$ identity of the mean-direction metric | 1/1 | 1/1 | 0.04 |
| A4 | $d=2$ on squares, sector refinement, Koebe's constant | 9/9 | 4/4 | 4.10 |
| A5 | Zero-mean row on $z_q$ | 5/5 | 2/2 | 5.11 |
| A6 | BIG7 split family | 20/20 | 1/1 | 0.00 |
| A7 | Separation decoys | 2/2 | 2/2 | 0.00 |
| A8 | Constants, area inequality, testability threshold, six triples | 15/15 | 2/2 | 2.55 |
| A9 | Comparison with BS-18; $d=2$ at antipodal labels | 6/6 | 4/4 | 8.59 |
| B1 | GP port of check.py at ten points, `rnfdisc` at three | 198/198 | 7/7 | 41.06 |
| B2 | Archimedean constant, two-sided bound, box-wide window | 26/26 | 4/4 | 0.79 |
| B3 | Sieve exponents, slopes, Minkowski | 6/6 | 6/6 | 0.19 |
| C1 | IR45 §§2–3 and constants | 11/11 | 3/3 | 0.42 |
| C2 | IR46 replay, §7 arithmetic, congruences, census | 19/19 | 5/5 | 63.06 |
| | **Total** | **338/338** | **46/46** | |

The 46 mutants, all rejected:

- A0: a wrong digest. A1: a non-holomorphic unitary twist; a non-flat metric on the line factor. A2: opposite sign of $D\cdot F/d$; $H/(dq)$ in IR42.2. A3: discount in every direction.
- A4: $r_1=4.5,\ 4.2,\ 4.02,\ 4.004$. A5: full discount; complement exponent $0.4$. A6: IR44 (1) informative on the split family. A7: labels $(0,0)$; gap $\frac1{16}$.
- A8: two legs give $\frac43+\frac1{\sqrt6}$; area inequality without the factor 2. A9: surface coefficient smaller for every $d$; BS-18 reaches (3) on sparse labels; local inequality without $\alpha v_p(c)$; bound shifted by $0.05$.
- B1: three sign changes in the field identities; different exponent 190; $S=-2$ at the pole over $T$; $5^{R-1}$ in $x_*$; the conjugate of $\eta$. B2: $\kappa=0$; $\vert\Delta\vert\vert V\vert$ without the maximum; window $0.25$ at $m=9$; constant $c_0$.
- B3: determinant degree 20 at $m=9$; the stated $\delta$ at $m=8$; any $\delta>\sigma/2$ at $m=8$; $E_m/(mD)\ge\frac1{200}$; slope against $1/(2m)$; Minkowski alone leaving $\log\lambda_m\ge0$.
- C1: a changed entry of $K_3$; normalisation $8/q_w$; third term above $1.12$. C2: truncated weights in the upstream `check_arch.py`; density above $1/8900$; certificate without the shifted Gauss valuations; $B_{p-3}$ in place of $B_{p-5}$; 37 as a good prime.

Mutants of the upstream certificates show that the checks are live. They say nothing about the mathematics of IR45 and IR46 beyond the certificate.

## 7. Disclosures

- **History of the verifier.** The interrupted session left 609 lines: stages A0 to A7, with no driver and no stage for BIG7, IR45 or IR46. This session completed the file. Its first complete version, `1b1c8ade…`, passed a full run with 325 checks and 37 mutants. Before that run a quick run exposed one inert mutant of my own in stage C2: the patch of the upstream script used a search string that lacked a space, so the patched file equalled the original. It was fixed. Three extensions followed, each with a full run in its own checkpoint directory: `d183ce5b…` (332 checks, 42 mutants), `9b7ff698…` (336, 44) and `b25ff9f6…` (338, 46). The landing gate then rejected the file name inherited from the interrupted session, because it contained an account label on the privacy denylist. The file was renamed to match this report and one sentence of its docstring was changed; a `diff` shows no other change. The renamed file, `5469aaa8…` (1,822 lines), passed a fifth full run. Its receipts agree with those of the fourth run in every check, detail and mutant, and differ only in timings. All five full runs passed with exit status 0. No file on the host was deleted.
- **Upstream code.** Stage C2 extracts the three pinned checkers from the bare clone, compares their digests and runs them with `python3 -I -B` inside the checkpoint directory on the verification host. Nothing else from the audited repository was executed.
- **Outside services.** The public Brox repository was fetched into a bare clone on the verification host. The two arXiv papers were read by the interrupted session. No private data left the workspace.
- **Local runs.** Single stages were run on the workstation in reduced mode while editing. The receipts above are from the host.
- **Guardrails.** No tracked file was edited, nothing was committed or pushed, nothing under the web UI prompt and output folders was touched, no Lean build was started, and no deletion command was used. The verifier was renamed once with `mv`.
- **Limits.** This is a paper audit with numerical support by one model family. Entries P4 to P9 and P11 are derivations of this audit and need a second reader before another lane relies on them.

## 8. Completion record

```yaml
completion_record:
  proved: "[implication | independent_audit | class] Lipman resolution, the Gillet-Soule calculus and Moriwaki's Main Theorem imply IR42 (3); IR42.1 implies IR42.2 and IR43.2; IR43.2 with Pasten's Theorem 1.10 implies IR43.1; the same inputs imply IR44.2, which implies IR44.3, IR44.1 and (9). Zero failed equalities in three hand passes. [theorem | unchecked | class] d=2, labels (0,1/2), any coprime a,b: H >= -alpha H/2, sharp (row (b,-a) at alpha=1; rows (2+i)^k). [implication | unchecked | class] BS-18 implies IR42 (3) for d>=3, alpha>=beta, consecutive minimal labels; coefficient gap beta(d-3)/(2d). [implication | unchecked | class] sector refinement adds (d-1)/(2d)(alpha^2/beta log r1 + beta log rz'); Koebe's constant 4 is sharp. [theorem | unchecked | class] the IR44 metric discounts the mean direction only; complement threshold beta/2 on z_q. [theorem | independent_audit | class] moving BIG7: local structure at ten points; -0.2864 < E_m/m - D_G/(8m+11) < 0.1003 for all m>=9 on the whole box; existence exactly for m>=9; slope 1/139 at power 16 is the fee L/8 of 1/3715 on a smaller box. [theorem | independent_audit | finite_test] IR45 sections 2-3 and constants; IR46 certificate replay."
  open_assumptions: "C1: IR42.1 and IR44.2, hence IR42.2, IR43.1, IR43.2, IR44.1, IR44.3, (9) and the sector refinement, stay QUALIFIED until a second reader derives IR42 section 4 (semistability from separation) and section 5 (modification formula on the integral model) and reads Moriwaki's hypotheses on the resolved cover against the full text. C2: IR45 sections 4-7 and IR37 not re-derived. C3: IR46 depends on IR37, IR33, IR26, CB62b and two 2026 preprints (BX-20). C4: the decimals of the BIG7 window are grid maxima in floating point."
  hunches: "U1 function-field replica of the two modifications as an exact test of the mechanism. U2 half-proof: the norm form x^n - eps y^n z^-r gives H >= -((n-1)/n) alpha H - O(1) for d=2 at gap r/n; only n=2 reaches -alpha H/2. U3 the decisive test of (3) is on separated runs, e.g. labels (0,1/12,1/2) with c a high prime power. U4 the log d cost cancels against the slit-plane gain only at d=2."
  refuted: "Variants only, no claim of the sources: discount in every direction or complement exponent above beta/2 in the IR44 metric; conformal radius above 4; IR42 (3) without separation; IR44 (1) as a test on the BIG7 split family; two legs giving 4/3+1/sqrt(6); BS-18 alone replacing (3) on separated runs; equal weights at the two places; slope against 1/(2m); moving BIG7 ruling out absolute shortness; sieve at m=8. Three ACTIVE_ERRATA rows proposed in section 4, not applied."
  do_not_redo: "No fourth same-family hand pass over IR42-IR44. IF a test of (3) has d>=3, alpha>=beta and g2 <= alpha/d + (d-1)beta/(2d), or d=2 with gap 1/2, THEN stop: it cannot fail. IF log n <= 633 log rad(xy) THEN IR43 (3) cannot be violated. IF a lane cites IR43.1, IR44.1 or (9) as a theorem THEN stop. IF a lane takes a bound on the orthogonal complement of the mean direction from IR42-IR44 THEN stop. IF 1/139 is read as a larger fee than 1/3715 or as evidence against absolute shortness THEN reject. IF m <= 8 THEN the sieve gives no points."
  gate_c_delta: "0/6 on the strict unconditional counter of the brief (Gate D in the ledger since 4abe889), unchanged. No movement of the trusted-import counter either (ledger: 1/6 anchors paper-closed, none from this audit)."
  research_leverage: "MEDIUM — verified audit: IR42-IR46 move from unaudited to QUALIFIED with zero failed equalities and an exact map of where the surface inequality carries load; the moving BIG7 slope 1/(8m+11) is verified with explicit constants; two unconditional bounds are new (d=2 at antipodal labels, consecutive labels via BS-18)."
  audit_needed: "IR42 sections 4 and 5 by a different model family or an Arakelov specialist (gate C1); entries P4-P9 and P11 of this report; IR37 and IR45 sections 4-7; BX-20 for IR46."
  next_attack: "Exact lattice reduction on separated runs (labels (0,1/12,1/2), c = 5^k or 2^k, k up to a few hundred) against IR42 (3) and its sector refinement; then the function-field replica."
  deliverables_sha256:
    report: "attacks/wave-20/fable52_bedrock_w20_brox_ir42_46_and_moving_big7_audit.md dd9c58ecab6e1d2a2d8b99e125a70f00a6488c8d1f23f4bfda36af8e299b76f7"
    verifier: "attacks/checks/fable52_bedrock_w20_brox_ir42_46_and_moving_big7_audit_check.py 5469aaa8c81d054fbb42a63abe2e40a14b0417b261fc07ec74aaa7a16362d759"
    inbox: "wiki/inbox/20261213-045500_fable52-bedrock-w20_brox-ir42-46-moving-big7_5469.md 708a3e2fb2db1a8fe22e12e9ea034885132fa6acf40e2c691cb1bad7601a8157"
```

Seal convention: replace the 64 hexadecimal characters on both the `report:` and `inbox:` lines by 64 zeros before hashing the UTF-8 LF bytes. The `verifier:` digest is the literal SHA-256 of the checker file. The inbox entry carries the same three lines.
