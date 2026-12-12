# Opus 5.5 cross-family Dual-List audit of `c6f0ed7` (with `37eb105`), `ef917bc` and `54988fc`

Wave 20 · Stage B · 12 December 2026 · audited pin `d118193` · [standalone verifier](../checks/opus55_audit_w20_c6f0ed7_ef917bc_54988fc_check.py) · [Gate C ledger](../../STRENGTH_LEDGER.md#L1-L21)

## Decision

- **`K_qual` stays 21.** The proposed arrow runs from the bounded-degree branch of `VojtaConjecture.Statement` to the free-threshold `EffectiveSubspace` at every $r\ge2$. Its verdict is **QUALIFIED**.
  - The linear half is verified: the exterior isolation lemma (7), the printed normal-height budget (8) and the maximizer reduction.
  - The curved half (B4.3–B4.6) is a coherent paper argument and no step fails. It imports weak toroidalization, movable-class Harder–Narasimhan theory and algebraic integrability, and it only sketches uniform realization and total-space descent.
  - The archive therefore does not literally yield the free-threshold statement by any argument checked here. If the edge is admitted after independent review, the free minimum becomes **20**; my Horn closure reproduces this. The printed minimum `K_exact` stays **28** in every scenario.
- **No audited claim is REFUTED.** Of 34 itemized claims, 31 are VERIFIED and 3 QUALIFIED: `c6f0ed7`/`37eb105` 14/1/0, `ef917bc` 7/2/0, `54988fc` 10/0/0. There are four errata and three nits (§4); none changes a verdict.
- **The `ef917bc` benchmarks hold.**
  - Benchmark (i) is recomputed independently. The weight-16 level-6 phase bound gives $t\ge271$ from the report's 19 phases, and $t\ge315$ from an independent pool of 419 dual vectors. The real slope $h=1.315788\ldots$ is now exact; the audited checker imported $h>1.315$.
  - Benchmark (iv) is also recomputed independently: shell mass 898,447,720 and cutoffs 97,119 / 372,074 / 1,503,534.
  - Benchmarks (ii) and (iii) are confirmed by replay only.
- **The LP-vertex theorem (15) is VERIFIED.** The proof is re-derived. Exact instances cover 80 random LPs and weight-two newforms at $N=67$ and $N=210$.
- **`54988fc` B3 and B5 are VERIFIED** at paper level, with exact finite controls. These include all six $R<c$ coarse-failure rows, recomputed from certified factorizations.
- **Gate C: 0/6.**

## 0. Custody, scope and HEAD drift

**Pins.** The brief named HEAD `d118193` (`d1181932cee2f1188b8151e0b0f6b124ce0182b3`). Every audited input equals its pinned blob in the checkout and in the synced copy on the compute host:

| Input | SHA-256 |
|---|---|
| *statements archive* *(private archive)* (346,624 bytes, 41 members, 314,896 payload bytes) | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| [EffectiveSubspace.lean](../../statements_only/statements_only/EffectiveSubspace.lean) | `6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7` |
| [VojtaConjecture.lean](../../statements_only/statements_only/VojtaConjecture.lean) | `85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd` |
| [`c6f0ed7` report](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md) | `b404b5f8b481b3003d4448e7961b26ec13b8a72dfb4437d95b5faf764e6a877f` |
| [`37eb105` report](astra63_w20_spar2_bmy_cluster1_collapse_vojta_iter_and_tail.md) | `ba9d30f88939623fc3ba4842812ebd96eb9dba59887b478e2ca21c9935c694fa` |
| [`ef917bc` report](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md) | `46386bd16f24a8448e4cb25f53d19cba2261927100d85985f38ea5b9f72058dc` |
| [`54988fc` report](astra63_w20_laguerre_booker_excess_and_ideal_class.md) | `46adc62936c5daf92f5a9fe6dc4a413e316a4b184927b133117bdc27f9586a97` |
| [`c6f0ed7` checker](../checks/astra63_w20_spar4_prym_genus3_higherg_bmy_check.py) | `3ebd44343013a3246f3f633778fdb9149a26a3181b427f27447501d7290a46b7` |
| [`37eb105` checker](../checks/astra63_w20_spar2_bmy_cluster1_collapse_check.py) | `cc4389d85cd9aa6b42d681cecf164f3361c30a4087ac2936c48b7dd62c89735e` |
| [`ef917bc` checker](../checks/astra63_w20_spar5_polar_duality_allcusps_check.py) | `572890183d2ee9a4b6d7434b517475f27086a7f3c7321aaf4b0842e65fd86724` |
| [`54988fc` checker](../checks/astra63_w20_laguerre_booker_excess_and_ideal_class_check.py) | `5fa81478ba5037221f7f23ad8a37362584a352bdc4be66c674142849bfed94d3` |

**HEAD drift.** HEAD is now `e8b7df3`, 19 commits after the pin: `e8b7df3`, `df5697d`, `48342cf`, `161b31c`, `23aa9a3`, `4beb839`, `bc42a83`, `974e3c9`, `0b30c36`, `d2f22a3`, `8ec7dca`, `3d5fa8d`, `9b618df`, `4fb6c2f`, `0ff3957`, `bf7b7d2`, `594a818`, `a81322e`, `2373279`.
- None of these commits touches an audited input; `git diff d118193 HEAD` on the 11 paths above is empty.
- The ledger at HEAD still records `K_qual = 21`, `K_exact = 28` and Gate C 0/6, and it marks the `c6f0ed7` edge as pending this audit ([STRENGTH_LEDGER](../../STRENGTH_LEDGER.md#L94)).
- The post-pin commit `3d5fa8d` announces a weight-16 "phase ceiling 339". I did not audit it. The pool bound $t\ge315$ of §2.3 does not exceed it. The post-pin commit `df5697d` adds free arrows to sharp Szpiro and reports the register unchanged at 21/28; it was not audited here either.

**Rules kept.**
- Every replay and every audit computation ran on the authorized AWS CPU host, in a fresh dedicated directory. Only light tooling ran locally: hashing, the privacy and H1 guards, and the wiki validator with its own `--math` fixtures.
- No `lean`, `lake` or `rm` command was run, and nothing was committed. The three deliverables are untracked files.
- No web-UI output, session ledger, secret share or blind clean-room file was read.
- The sealed holdout H1 was neither evaluated nor written. A count-only run-time guard reports zero full or strong matches in all three deliverables.

## 1. `c6f0ed7` with `37eb105`

### 1.1 Itemized verdicts

| # | Claim (report anchor) | Verdict | Evidence |
|---|---|---|---|
| 1 | Genus-3 Prym no-go for **every** finite étale group ([B1](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L13-L28)) | VERIFIED (paper) | Re-derived from the specialization test. In characteristic zero every connected finite étale cover extends over a trait, whatever its monodromy, nonabelian or outside the Heisenberg tower. At a $4+4$ split the product polarization makes the Prym theta divisor reducible, while the source special fibre stays irreducible. The pair space is irreducible. Exact counts: $63=28+35$ even-subset labels, and $2g-2=26$ for the Recillas incidence curve. |
| 2 | Price ledger (2)–(3): $\Delta_*\ge0$, $\alpha_j\ge1/36$ and bridge counts by $r$ ([B2.1](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L44-L75)) | VERIFIED; nit N1 | Brute force over all 55,692 sorted primitive four-residue packets with $3\le m\le48$ and $g\ge2$; the audited checker covers 11,505 with $m\le32$. Minima of $\alpha$ for $r=0,1,2$: $1/18$, $1/18$, $1/36$. Bridge counts: 0, 0, 1. The case $r=3$ cannot occur. |
| 3 | Slopes $24/23$, $71/69$ and the equality case $23/24$ ([B2.2](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L76-L103)) | VERIFIED (conditional on BMY, as stated) | Exact re-derivation of: the passports $(4,1,1)$, $(4,2)$, $(6)$; Riemann–Hurwitz; the normalized $23/24$ value. |
| 4 | Floors $12m/(12m-1)$ and $(36m-1)/(36m-3)$ at every $m=2^a3^b$ ([B2.3](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L105-L125)) | VERIFIED (BMY-conditional) | Exact slope identities for all $2^a3^b\le10^6$. Double and triple blocks: $A$, $1-A$, $B(r)$, and the triple passports $(3,3,3,1,1,1)$ in degree 36. The asymptotic losses are $1/(12D)$ and $1/(18D)$. |
| 5 | Fixed-curve equivalence ([B3.1–B3.2](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L136-L166)) | VERIFIED (paper) | $X^3+1=(1+\xi)^3z(z-1)(z-1+\xi)$. $D_8$ is smooth, because its singular ideal is irrelevant. The iteration keeps $C+u+v+w=2$, giving $C_n=2-2^{1-n}$ and slope $2^n/(2^n-1)$. |
| 6 | $J(D_8)\sim E_0\times E_{1728}^2$ ([B3.3](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L167-L184)) | VERIFIED | $\tau$ preserves $D_8$ and is an involution. Both $\tau$ and $\sigma\tau$ have 4 fixed points. The identity $16su^4=(1-v^2)((2-s)+(2+s)v^2)$ holds, and the reversed quadratic serves as a negative test. Point counts for $p<400$ match $E_0$ plus two $j=1728$ factors. |
| 7 | $X(8)\to F_4$ has degree 2 ([B3.3](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L167-L184)) | VERIFIED | $\langle T^2,ST^2S^{-1}\rangle\subset\mathrm{PSL}_2(\mathbb Z/8)$ has order 32 and commutator $5I$. Its derived subgroup has order 2, with quotient $C_4\times C_4$. |
| 8 | $X(12)\to D_8$ has degree 4 ([B3.3](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L167-L184)) | VERIFIED | Groups of orders 72 and 576. The kernel is elementary abelian of order 8. $X(6)$ has genus 1, and the three cusp inertia directions are independent. |
| 9 | Exterior isolation lemma (7) and height budget (8) ([B4.1](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L213-L246)) | VERIFIED; nit N2 | The proof re-derives: supermodularity, the metric lemma, and the derived counting operator, which forces $j=k$. Of 160 random rational arrangements ($r=3..6$), 120 carry exact metric certificates. All 120 have $\dim\mathcal W=1$ with $\bigwedge^kM\in\mathcal W$. (8) is checked through $r=80$ and analytically. |
| 10 | Maximizer-is-relation reduction ([B4.2](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L247-L260)) | VERIFIED as a reduction | It needs (9) on a dense open, which is the curved input. |
| 11 | Curved components (10)–(13), finite certificates, realization and descent ([B4.3–B4.6](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L261-L356)) | **QUALIFIED** | Coherent, and no step fails. It rests on imported theorems and sketched uniformity (§1.2). |
| 12 | Free-register scenario: 49 or 52 gates with minimum 20; printed 17 gates with minimum 28 ([B4.7](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L357-L369)) | VERIFIED (finite) | Independent closure gives the same canonical rule digests and the same minima. |
| 13 | Degree-16 Lang–Silverman obstruction and the exact maximum (14) ([B5](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L371-L411)) | VERIFIED (arithmetic); weak approximation is paper only; erratum E4 | Packets: $p=3,5$ with proven primes and $p=7$ by BPSW; the primes $Q$ have 64, 551 and 2,206 bits. Tate invariants: $c_4=1$, $c_6=-1-864t$, $\Delta=-t(1+432t)$. The Bernoulli sums are negative for every $p\nmid l$, with unweighted mean $-1/(6p)$. The chain $H/12+(\log R)/2+\log m<m^2H/12$ is checked for $2\le m<2000$ and proved analytically. |
| 14 | `37eb105` register: `K_qual = 21`, `K_exact = 28` under the frozen 48/17 rules plus three BMY edges ([§2.3](astra63_w20_spar2_bmy_cluster1_collapse_vojta_iter_and_tail.md#L113-L132)) | VERIFIED (finite) | Independent closure: free, 48 gates, minimum 21; free with the BMY edges, 51 gates, minimum 21; printed, 17 gates, minimum 28. Digests `c00987fa…`, `1b5ecf21…`, `09ef11b9…`. |
| 15 | Checker replays: `c6f0ed7` 31/31 and `37eb105` 37/37 ([B6](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L413-L431)) | VERIFIED (replay) | §8. |

### 1.2 The free-register gate and the `K_qual` verdict

**Literal side.** The verifier's custody stage pins 34 literal tokens of the two archive files.

`EffectiveSubspace`:
- Heights are absolute: `affineHeight` divides by $[K:\mathbb Q]$ (:27); forms prepend 1 (:29); `listHeight` is the row supremum (:31).
- Proximities are normalized by the norms of $x$ (:35–36).
- The theorem quantifies over all $r,R,n,K,L,T$, frames and $x\ne0$, with `2 ≤ r` (:61–64).
- Hypothesis exponent: $-(r+1/(n+1))[K:\mathbb Q]h(x)$ (:65).
- Threshold: `singleBound · (1 + listHeight + log|disc K| + Σ_{v∈T} log Nv) < h(x)` (:66–67).
- Conclusion: a normal $y\ne0$, $y\cdot x=0$, with $h(y)\le4^r(r+1)^2(1+\mathrm{listHeight})$ (:68).

`VojtaConjecture`:
- Heights are divided by $[F:k]$ (:182, :186) and then by $[k:\mathbb Q]$ (:324–325), so they are also absolute.
- The exceptional set at level $e$ (:312–314) is the union of the boundary supports, the chart complements, the non-unit locus of the first section, and the zero loci of all nonzero bounded integer polynomials in the atlas coordinates.
- The bounded-degree branch (:340–343) holds for every finite $S$ and every $F$ with $[F:k]\le r$, off the exceptional set at level $\max(G\,g,B)$. Its error is `logRoot F + B + weilTerm` (:327–332).

**Matching, item by item.**
- *Heights:* absolute on both sides.
- *Base field:* $x$ and the returned $y$ stay over $K$. The bounded-degree lifts inside the proof pay bounded normalized differents, and `logRoot K` $\le\log|\mathrm{disc}\,K|$.
- *Places:* taking $S$ to be the archimedean places and the rational primes below $T$ costs $O(1+\sum_{v\in T}\log Nv)$.
- *Quantifiers over $r,R,n,e,S,\varepsilon$:* the replacement threshold $C(r,R,d,n)$ has only the allowed arguments. B4.2 takes $\eta<1/(2r(n+1))$, and each certificate uses finitely many exceptional levels and epsilons.
- *Printed normal:* (8) returns the printed height bound.
- *Threshold:* `singleBound` is replaced by a computable $C$, which is the Frontier-14 meaning of "free".

So no hidden constant, base-field, normal-height or quantifier mismatch blocks the arrow. The one genuine difference is the **shape of the exceptional set**. Vojta's set is curved, but the Subspace statement needs a single hyperplane relation with a printed height. That is exactly what the curved half must supply.

**Proof side.** The linear half (items 9–10) is verified. The curved half is where the remaining risk lies:

- B4.3 justifies every conormal constraint (10) by Abramovich–Denef–Karu weak toroidalization and Vojta on each quotient base. The step putting $(f'^{-1}T')_{\rm red}$ inside $Z+\sum_{J_f}\pi^*D_i$ (the "support payment") is the most delicate local argument.
- B4.4 treats the limiting functional $\alpha$ as a movable class. This is BDPP duality, used implicitly. It then applies Greb–Kebekus–Peternell HN filtrations and tensor-slope additivity, and Campana–Păun algebraic integrability, to the fractional lattice (11). This needs the Frobenius bracket to respect the weights in (11)–(12).
- B4.5 builds the full jet tensor and (13).
- B4.6 has seven items. Items 3–5 and 7 cover realization, uniformity over coefficient strata, Vojta on total spaces, and descent, and they are sketched rather than written out.

Each imported theorem is cited at the strength the argument needs, and I found no failing step. The report itself names the same review priorities: the support payment in (10), the bracket in (11)–(12), and total-space descent. It also states that the B4.7 scenario does not replace 21/28 before review ([List A item 4](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L433-L439)).

**Verdict on the brief's two questions.**
- (1) `VojtaConjecture.Statement` is **not shown to literally imply** free-threshold `EffectiveSubspace` at all $r\ge2$. The implication is a proposed paper arrow, QUALIFIED.
- (2) **`K_qual` = 21.** It drops to 20 only if the curved half passes an independent geometric review. The closure for that case is verified: 49 or 52 gates, minimum 20, digests `9850649e…` and `f3f19fbc…`.
- **`K_exact` = 28** in all scenarios. The edge has a free threshold, not `singleBound`, so it never enters the printed register. As a control, misfiling it as printed would lower the printed minimum to 27.

## 2. `ef917bc`

### 2.1 Itemized verdicts

| # | Claim (report anchor) | Verdict | Evidence |
|---|---|---|---|
| 1 | LP-vertex theorem (15): $M=\lceil N^{3/2}\rceil$, $s=\lceil N^{5/4}\rceil$, Sturm prefix retained ([§6](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L293-L301)) | VERIFIED | Proof re-derived (§2.2). 80 random exact LPs and two modular instances. |
| 2 | Exponents: $D_f(S)\succeq N^2$ and the Deligne cap $s\sqrt M\preceq N^2$ ([§6](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L293-L301)) | VERIFIED, with an imported input | $5/4-3/2+9/4=2$ and $5/4+3/4=2$; the mass exponents are $15/8$ and $7/4$. The bound $D_f([1,M])\succeq N^{9/4}$ is round 4's (11) at $\beta=1/2$, which was not re-audited; the only $N^{-o(1)}$ loss is inherited from it. No $m_f$ enters (15), and $B+d=N^{1+o(1)}$ makes $l/s\to1$. |
| 3 | (i) Weight 16, level 6: 19 phases give $t\ge271$, $k(1)>369$, $k(533)>288$, worst at $j=200$ ([§1.4](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L71-L85)) | VERIFIED independently; erratum E3 | §2.3. |
| 4 | (ii) Functional heights 1 on all 16 targets, operator heights $t=\kappa_1=2$ on two $N=210$ targets, and polar minimum 1 at $N=110$ ([§4](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L199-L267)) | QUALIFIED: replay only | Replay: `ac` and `w1` height 1 on 16/16 targets; `op` height 1 on 14 and height 2 on 210.2 and 210.4, with `ternary excluded: nodes/cuts/Farkas [1, 288, 1]` and `[11, 1243, 6]`; `space 110 op 30 68 68 (2, 15, 15) ternary 36 lambda >= 1`. |
| 5 | (iii) Gluing index 4 at $N=1110$ ([§2](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L104-L132)) | QUALIFIED: replay only | Replay line `index 1110 37 310 4 1`. The other eleven replayed gluing steps at the six levels have index 1. |
| 6 | (iv) $N=53130$: shell mass 898447720 and cutoffs 97119 / 372074 / 1503534 ([§3.2](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L169-L197), [§6.1](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L303-L309)) | VERIFIED independently | §2.4. |
| 7 | All 45 first jumps on the 15 Frey rows ([§3.2](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L177-L197)) | VERIFIED independently | Exact $K\,A(L-1)<m_f\le K\,A(L)$ for $K=118,16,2$. The $m_f$ are earlier-round inputs. |
| 8 | Old-level genus, label count and full rank $a=\sum_L\dim S_2^{\rm new}(L)\,\tau(N/L)^2$ ([§4.1](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L203-L231)) | VERIFIED | Recomputed from PARI new-space dimensions at all eight levels; $(g,J,a)$ match the table. |
| 9 | Checker replay: 9 batches with controls ([§7](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L326-L337)) | VERIFIED (replay) | §8. |

### 2.2 The LP-vertex theorem (15)

Put $d=g-1$ and $l=s-B-d-1$. The scaled optimizer $(l/M)u^\ast$ is feasible for the budgeted LP $\{C_-u=0,\ |u_i|\le1,\ \|u\|_1\le l\}$.

- **Fractional entries.** At a vertex, at most $d+1$ entries satisfy $0<|u_i|<1$. Otherwise a kernel direction exists on $d+2$ of them that fixes their signed sum. Moving along it keeps the budget and signs, so the point is not a vertex.
- **Saturated entries.** At most $l$ entries are saturated.
- **Conclusion.** The support has size at most $l+d+1=s-B$. Adjoining the prefix gives $|S|\le s$ and $D_f(S)\ge a\cdot u\ge(l/M)D_f([1,M])$.

The complement $C_-$ is the full mixed complement, oldforms included, so oldspace needs no separate treatment.

**Random instances.** The verifier runs this argument constructively in exact arithmetic on 80 random LPs ($d\le6$, $M\le70$). It moves along explicit kernel directions until at most $d+1$ entries are fractional. Floating simplex output only proposes vertices; every value is certified by an exact primal point and an exact dual vector of equal value.

**Modular instances.** In each case the target is the first rational newform whose joint eigenspace for the listed primes is a line in the full cusp space. The complement rows $(T_p-a_p)S_2$ have exact rank $g-1$. The support comes from a budgeted simplex vertex, and $D_f(S)$ is the exact restricted optimum.

| $N$ | $M$ | $s$ | $B$ | $g$ | primes | $D_f([1,M])$ | $D_f(S)$ | $(l/M)D_f$ | $\vert S\vert$ |
|---|---:|---:|---:|---:|---|---:|---:|---:|---:|
| 67 | 549 | 192 | 5 | 5 | 2, 3 | 6865 | 4722.211 | 2275.829 | 190 |
| 210 | 3044 | 800 | 41 | 41 | 11, 13, 17 | 48216.828 | 29541.207 | 11373.089 | 775 |

Here $B$ is PARI's `mfsturm` value for the cusp space. Since (15) allows any prescribed reservoir of size $B$, the prefix length only fixes the instance.

### 2.3 Weight 16, level 6 (benchmark i)

The verifier reads the two round-3 lifts $u,w$ as literals from the digest-pinned checker and recomputes everything else:

- $\dim S_{16}(\Gamma_0(6))=13$. The integer kernel of the $13\times32$ coefficient matrix has rank 19 and is saturated (all elementary divisors are 1).
- $Aw=533\,Au$, and $\|u\|_\infty=1842$, $\|w\|_\infty=1084$. The response $Au$ is **primitive** in the image lattice; this is certified by an HNF with an exact transformation.
- $x\mapsto\sum u_na_n$ is a Hecke eigenfunctional at $p=5,7,11$, with eigenvalues $-314490$, $2025056$ and $110255052$. The joint eigenspace is a line, and $\lambda_5$ is a simple root of $\mathrm{charpoly}(T_5)$. The normalized target has integral coefficients, and $r_M=\sum a_n(f)u_n=15552000000$.
- **Exact slope.** The real slope comes from the LP $D_c=\max\{c: cu+B^tz\in[-1,1]^{32}\}$, solved with an exact vertex (20 tight coordinates) and an exact dual of equal value. The result is $h=1/D_c=942998645748313813871711142434576299153736782798442145015732/716679888906158582327674383015781312137801877108170508265009\approx1.315788$. This makes the round-3 import "$h>1.315$" an exact fact.
- **Replication.** The report's 19 coordinate phases come from an LLL dual basis, with representatives on a row minor. They give $k(1)>369.235$ and $k(533)>288.639$, and a minimum of $270.5922$ over $1\le j\le823$, attained at $j=200$. For $j\ge206$ the real bound $jh>271$ applies. Hence **$t\ge271$**, exactly as claimed.
- **Independent pool.** Fincke–Pohst on the reduced dual Gram gives 400 short vectors, each with an exact representative. Together with the 19 this makes 419 vectors. They give $k(533)>364.491$ and a minimum of $314.2128$ at $j=55$, so **$t\ge315$**. All bounds stay below the explicit lift heights 1842 ($j=1$) and 1084 ($j=533$). The report's "rounded ratio 542" is $1084/\lceil h\rceil$.

### 2.4 Frey masses and the record shell (benchmark iv and the 45 jumps)

For each of the 15 rows the curve is rebuilt as the unique twist by $\pm1,\pm2$ of $y^2=x(x-a)(x+b)$ with conductor exactly $N$, in minimal form. Its $a_p$ at $41\le p\le59$ match naive point counts. Prefix sums from PARI `ellan` give $A(L)=\sum_{d\mid N}S(\lfloor L/d\rfloor)$.

- All 45 cutoffs match, with $K\,A(L-1)<m_f\le K\,A(L)$.
- For ID 21 ($N=53130$, $m_f=1579253760$) the predecessors are 13383461, 98703303 and 789626780, and the labels are 303204, 1161705 and 4694459.
- At $\kappa=1/3$: $L=17710$, with 55280 labels (not $\sigma(N)/3=55296$) and mass 1064133, so the height is at least 1485.
- W1 has length 1997346 and mass 622718744, so the height is at least 3.
- The shell $(M-s,M]$ with $M=12246437$ and $s=806631$ has mass 898447720 and 66576 zeros; the full mass is 9302742228. Ternary is excluded; height two survives, since $1796895440\ge m_f$.

## 3. `54988fc`

### 3.1 Itemized verdicts

| # | Claim (report anchor) | Verdict | Evidence |
|---|---|---|---|
| 1 | Diagonal theorem: root rate $5/3$ for unit filters of fixed degree ([B3](astra63_w20_laguerre_booker_excess_and_ideal_class.md#L48-L71)) | VERIFIED (paper + numerics) | $f'(t)=4u/(1+u)$, $t_\ast=16/15$, $u_\ast=3/5$, $\lambda=\log(5/3)$. $f-3t/2$ has maximum $\lambda$. (S) is checked exactly (§3.2). |
| 2 | Random theorem: discard, conditional covariance, cofactor approximation, small ball and net ([B3](astra63_w20_laguerre_booker_excess_and_ideal_class.md#L72-L93)) | VERIFIED (paper) | §3.2. |
| 3 | Eighth-root projection $w=t/(1+v)$ ([B5](astra63_w20_laguerre_booker_excess_and_ideal_class.md#L192-L212)) | VERIFIED; erratum E5 | $w^4=\frac{1-v}{1+v}\frac1{2(1-y)}$ and $w^8=y/(4(1-y)^3)$ are exact identities. $\vert u\vert=1$ follows from $b^2+4ac=(a+c)^2$. |
| 4 | Dyadic normalization: the allowed ideal lies between $\mathfrak A$ and $2^{-41}\mathfrak A$ ([B5](astra63_w20_laguerre_booker_excess_and_ideal_class.md#L192-L212)) | VERIFIED (paper) | $d_w\le e_w-1+v_w(e_w)$ bounds the normalized different below 5 when $[L:\mathbb Q]\le16$. The dyadic normalization costs a bounded power of 2. |
| 5 | All eight directions: index exponent $\equiv i\pmod8$, giving at least $i\log(c/2)/16$ ([B5](astra63_w20_laguerre_booker_excess_and_ideal_class.md#L192-L212)) | VERIFIED (paper) | Each direction keeps all odd and archimedean bounds, and $F^\times$ takes values in $8\mathbb Z$ at the totally ramified primes. |
| 6 | All powers: (U); $E_{8m}=4m\log q+O_m(1)$ at $A=64m$; $E_m\ge(m/2)\log q-O_m(1)$ ([B5](astra63_w20_laguerre_booker_excess_and_ideal_class.md#L192-L212)) | VERIFIED | $E_{8m}\le8E_m$ by powers of a witness. The line term is the minimum in (U) at $A=64m$ for $q\in\{3,5,7\}$, $m\le3$. Counterfamily minima are $q^8$ at $A=16$ for $q=3,5,7,11$. At $A=2$ the control gives $31<5^8$. |
| 7 | Slack-sign comparison: refined saving $4\log Q$ versus class charge $\tfrac12\log\mu$ ([B5](astra63_w20_laguerre_booker_excess_and_ideal_class.md#L214-L222)) | VERIFIED | $\mu\le N\mathfrak A=Q^8$ gives the magnitude comparison for every admissible triple. The report correctly says this does not cancel a positive $E_8$. |
| 8 | Six $R<c$ coarse-failure rows ([B6](astra63_w20_laguerre_booker_excess_and_ideal_class.md#L243-L253)) | VERIFIED independently | §3.3. |
| 9 | B7 constants and rare-triple inequalities ([B7](astra63_w20_laguerre_booker_excess_and_ideal_class.md#L255-L273)) | VERIFIED | The dyadic and shorter-scale inequalities, $\binom{n-1}{j-1}j^{j-1}\ge n^{j-1}$, and the $\log j!$ bound. |
| 10 | Checker replay 12/12, with the stdout digest equal to the report's ([reproduction](astra63_w20_laguerre_booker_excess_and_ideal_class.md#L275-L285)) | VERIFIED (replay) | §8. |

### 3.2 B3: the $5/3$ barrier

**Saddle formula (S).** $K_{n+a}(-4nt)$ is computed exactly from the binomial formula for $t\in\{16/15,13/10,2\}$, $a\in\{-1,0,1,2\}$ and $n=100,200,400,800$.

- $n(\mathrm{ratio}-1)$ stays bounded, at most $8.12$ in absolute value, and converges geometrically. At $t_\ast$, $a=-1$ the values are $-6.885$, $-7.506$, $-7.893$, $-8.113$, consistent with the $O(1/n)$ claim.
- The sign $(-u)^{-a}$ matters: $(+u)^{-a}$ is rejected.

**Random theorem.** Each step re-derives:
- The discard exponent is $\log3-4t_\ast/5=0.2453<\lambda=0.5108$.
- Retained summands are $\ll e^{(\lambda-1/2)n}$, because $f-3t/2\le\lambda$ and $t>1$.
- Window sums of $|A_p|^2$ give a covariance floor of $e^{2(\lambda-\epsilon/5)n}$.
- With $R=3e^{(\lambda-\epsilon)n}$ the ball has conditional probability $\ll(Re^{-(\lambda-\epsilon/5)n})^{2d}\asymp e^{-1.6d\epsilon n}$.
- The net has $e^{1.1\epsilon n(2r+1)}\le e^{2.2(r+1)\epsilon n}$ points, and the union bound is summable because $1.6(2r+3)>2.2(r+1)$.
- The characteristic-function step needs only small phases, $|\xi|\,|C_pq|\ll e^{-(1/2-\epsilon)n}$.

B2's $9^{10}<2^{33}$ and $\Re s\ge8/5$ on $|z|=1/9$ are exact.

### 3.3 B5 and the six $R<c$ rows

Set $b=1$, $c=a+1$ and $N=a+c$. The verifier factors $a$, $c$ and $N$ completely through cyclotomic pieces $\Phi_d(2)$ and $\Phi_d(10)$, with proven primes. From the factor lists it then re-derives:
- $R=\mathrm{rad}(abc)$;
- $Q=\prod p^{\lfloor k/2\rfloor}$ and $N/\mathrm{rad}N$;
- the fundamental discriminant of $\mathbb Q(\sqrt{-ac})$;
- the reduced form of $\prod\mathfrak p_+^{8\lfloor k/2\rfloor}$, by PARI composition.

| $a$ | $\log(c/R)$ | $Q$ | $\mu$ | coarse | refined = charge |
|---|---:|---:|---:|---:|---:|
| $2^{69}$, $2^{129}$ | 0.40547 | 5 | 390625 | $2\log5$ | $4\log5$ |
| $2^{189}$ | 2.60269 | 5 | 390625 | $2\log5$ | $4\log5$ |
| $2^{249}$ | 0.40547 | 25 | 152587890625 | $6\log5$ | $8\log5$ |
| $2^{339}$ | 0.40547 | 17 | 6975757441 | $2\log17$ | $4\log17$ |
| $10^{33}$ | 0.09531 | 43 | 11688200277601 | $2\log43$ | $4\log43$ |

All entries agree with the report. In every row the class charge $\tfrac12\log\mu$ equals the refined saving exactly and exceeds the coarse saving $2\log(N/\mathrm{rad}N)$. For the last row $\Delta_F=-330578512396694214876033057851240$, and the reduced form is $[11688200277601,\pm4842210479734,7070774969462358099]$.

## 4. Errata and nits

- **E1 (brief).** The two `c6f0ed7`/`37eb105` paths named in the brief do not exist. The audited files are the spar4 and spar2 reports and checkers listed in §0.
- **N1 (`c6f0ed7` B2.1).** "$r=0,1,2,3$ give $0,0,1,3$ bridge partitions" and the fourth bound $1/18$ describe an empty case. Three involution residues $m/2$ force the fourth to be $m/2$, and then $g=1$. Harmless.
- **N2 (`c6f0ed7` (8)).** The budget $4^r(r+1)^2$ is loose. Since $s\le2^r$, $\log((r-1)!)\le r^2$ and $\log(s!)\le rs$, the left side is at most $2^r(r+1)^2(1+H)$ for every $r\ge2$. Harmless.
- **E3 (`ef917bc` §1.4 and its checker).** The phase replay imported "$h>1.315$" from round 3. The exact $h\approx1.315788$ in §2.3 closes this dependency, and no figure changes.
- **E4 (brief wording).** The brief states the degree-16 claim as $\sup B(l)/l^2=(1+O(1/p))\,h(j)/(12p^2)$. The report proves the sharper exact maximum $\max_{l\ne0}B(l)/l^2=B(p)/p^2=H/(12p^2)$, and that is what is verified.
- **E5 (`54988fc` B5 scope).** "At every odd $p\mid c$ … $y$ has order one" needs $v_p(c)=1$. This holds in the counterfamily, where $c=q^2r-1$ is squarefree and (U) is applied. Stated generally, it needs that hypothesis.
- **N3 (`ef917bc` (ii), (iii)).** These benchmarks rest on the audited checker's computations, replayed here but not recomputed independently.

## 5. List B — certified by this audit

1. **Register minima.** The closure is independent and the digests match:
   - free, frozen 48 rules: 21;
   - free with the three BMY edges: 21;
   - free with the proposed Vojta⇒Subspace edge: 20, with or without the BMY edges;
   - printed: 28; with the edge misfiled as printed: 27.
2. **The exterior isolation lemma (7) and the budget (8)** as proved mathematics, with 120 exact random certificates.
3. **The Prym obstruction** for every finite étale group (paper), with counts 63 and 26.
4. **BMY ledger and fixed curves (BMY-conditional):**
   - the BMY price ledger and the slopes $24/23$, $71/69$, $12m/(12m-1)$ and $(36m-1)/(36m-3)$ for every $m=2^a3^b$;
   - $J(D_8)\sim E_0\times E_{1728}^2$;
   - degree 2 for $X(8)\to F_4$ and degree 4 for $X(12)\to D_8$.
5. **The degree-16 Lang–Silverman packets** and the exact maximum (14), as arithmetic.
6. **The LP-vertex theorem (15)**, with exact modular instances at 67 and 210.
7. **The weight-16 benchmark** with exact $h$ and $r_M=15552000000$: $t\ge271$ from the report's phases and $t\ge315$ from an independent pool.
8. **All 45 Frey jumps and the $N=53130$ shell** (898447720; cutoffs 97119, 372074, 1503534).
9. **`54988fc` B3**: the $5/3$ diagonal and adaptive random barriers (paper), with (S) checked exactly to $n=800$.
10. **`54988fc` B5 and B6**: (U), all powers, all eight directions, the slack magnitude comparison, the counterfamily minima, and the six $R<c$ rows from certified factorizations.

## 6. List A — open after this audit

1. **The curved half of B4 needs independent review.** B4.3–B4.6 need an independent geometric review before the free Vojta⇒Subspace edge can be admitted. The review should cover the support payment (10), the bracket (11)–(12), uniform realization and total-space descent. Until then `K_qual = 21`.
2. **Replay-only results and imported inputs.** `ef917bc` (ii) and (iii) are replay-only. These imported inputs were not re-proved:
   - round 4's $D_f\succeq N^{9/4}$;
   - the 15 period degrees $m_f$;
   - round 3's exact $t=1084$ at $j=533$ and $1691\le\kappa_1\le1842$.
3. **Questions the reports leave open:**
   - integral rounding of (15) and the W1 exponent $23/12$;
   - the full weight-16 optimum;
   - the estimate (C) and finiteness of the unmatched excesses;
   - an absolute section and the printed modulus.
4. **`c6f0ed7` B5.** Its global points come from weak approximation and were not constructed. The archive's `OverGround` and `HeightGap` conjuncts remain outside it.

## 7. Gate C

**0/6 universal anchors closed** ([ledger](../../STRENGTH_LEDGER.md#L1-L21)).

| Anchor | Effect of the audited results |
|---|---|
| ABC | The fixed-curve equivalence and the BMY slopes are conditional. There is no unconditional abc or printed tower. |
| AXD | Sparse real separation and finite jump/shell certificates, but no bound on $m_f$. |
| ERH | None. The $5/3$ barrier constrains a method. |
| ARTIN | None. The unmatched-excess reduction stays conditional. |
| DED | None. |
| GEOM | The free Subspace edge is QUALIFIED and not admitted. The Prym and Lang obstructions are negative results. |

## 8. Replay receipts and the independent verifier

All runs used the authorized 8-vCPU AWS CPU host with Python 3.12.3, SymPy 1.14.0, SciPy 1.18.1, NumPy 2.5.5, mpmath 1.3.0 and PARI/GP 2.15.4. Wall and user times are in seconds; peak memory is the maximum resident set in KiB.

| Run | Options | Result | Wall | User | Peak KiB | stdout SHA-256 |
|---|---|---|---:|---:|---:|---|
| `c6f0ed7` checker | `--selftest --repo` | exit 0; 31 mutations rejected; `PASS: exact finite checks only` | 4.24 | 4.21 | 72,404 | `be80b7693b9a2785588f7533f51c3db4c5b94a8d7dfdeb922ce96bb1240e8e76` |
| `37eb105` checker | `--selftest --archive` | exit 0; `free 51/37/21`, `printed 17/40/28`; 37/37 | 0.97 | 0.94 | 63,836 | `531b54bde49cc6f4df804003f88da3acef415f5c639bdc0a9e5549233f6e9509` |
| `ef917bc` checker | `--selftest --jobs 3 --cache-dir` (cold) | exit 0; `verified 9 batch(es)` | 821.56 | 1454.31 | 3,141,948 | `42987af780f57d81da36f2476fabbad65b69575df06b2d4712b7b53a53c130d2` |
| `54988fc` checker | `--selftest --repo --work --jobs 4` | exit 0; `rejected 12`; PASS | 633.85 | 1226.80 | 1,309,644 | `82d547edeb3178b977627ce78a50cae2c6ee81c0d5637969eeadad6a9a8784a5` (equals the report's) |
| this verifier | `--repo . --work EMPTY --jobs 6 --selftest` | exit 0; 12 stages; 27 mutations rejected; PASS | 347.01 | 432.55 | 863,456 | `968ed815c144d45821fc3ec5c407045738d3a7993f643b3e6b5e68262463fc04` |

**Verifier.** SHA-256 `44c59b0ee17aa0f9d906782c04e3f4233558e9b4123adaffc0d1cea67aba8781`.
- It imports nothing from the audited checkers and runs none of them.
- Two kinds of data are read as literals through `ast` from digest-pinned files: the frozen Horn rule strings of the `37eb105` checker, and the two weight-16 lifts of the `ef917bc` checker.
- Floating simplex output only proposes vertices; every LP value is certified exactly by a primal point and a dual vector of equal value.
- PARI's modular-forms routines, `ellan`, `factor` and proven-mode `isprime` are trusted, not formally verified.

The `--selftest` mutation controls cover:
- an altered printed normal height and a shifted archive line;
- dropping the free edge, filing it as printed, and a one-digit digest change;
- a raised incidence count, and dropping the exponential factor of (8);
- an unpaid extra different, numerator 11, and an erased bridge cost;
- a doubled $E_0$ term, and $T$ in place of $T^2$;
- a multiplier divisible by $p$;
- a corrupted complement row, and a claimed value above the box optimum;
- a shifted jump, a shell mass off by one, and $m_f$ above the cap;
- a changed lift coordinate, a doubled non-primitive lift, and a corrupted dual vector;
- $\tau$ in place of $\tau^2$;
- $(+u)^{-a}$, and $t_\ast=17/15$;
- coarse and refined swapped, 256 for 512, and $(1-y)^2$ in the $w^8$ identity.

```sh
python3 -B attacks/checks/opus55_audit_w20_c6f0ed7_ef917bc_54988fc_check.py --repo . --work EMPTY_DIR --jobs 6 --selftest
```

## 9. Completion record

**Seal convention.**
- The verifier hash is the ordinary file SHA-256.
- To avoid self-reference, each Markdown file's SHA-256 is taken over its complete UTF-8 bytes after replacing only the 64-hex values on its own `report` and `inbox` lines below by 64 zeros.
- The submission tool assigns the inbox name, so the `inbox` line gives the unique agent/topic pattern.
- The handback supplies the literal file hashes and the assigned name.

```yaml
completion_record:
  proved: "Audit of c6f0ed7 (with 37eb105), ef917bc and 54988fc: no claim REFUTED. K_qual stays 21: the bounded-degree Vojta => free-threshold EffectiveSubspace edge (all r >= 2) is QUALIFIED; its linear half (7)-(8) is verified, no literal height, field, place, quantifier or normal-height mismatch blocks it, and admitting it would give 20 (printed 28 unchanged). The LP-vertex theorem (15) is verified with exact modular instances at N=67 and 210. Weight 16, level 6: exact h = 1.315788..., r_M = 15552000000, t >= 271 from the 19 phases and t >= 315 from an independent dual pool. N=53130 shell mass 898447720 and cutoffs 97119/372074/1503534 recomputed. 54988fc B3 5/3 barrier and B5 all-powers, all-direction obstruction verified at paper level, with the six R<c rows from certified factorizations."
  open_assumptions: "Curved half of c6f0ed7 B4 (weak toroidalization, movable HN and algebraic integrability, uniform realization, total-space descent); round-4 N^(9/4) input, the 15 period degrees and round-3 enumerations; ef917bc benchmarks (ii)-(iii) replay-only; 54988fc estimate (C) and excess finiteness."
  refuted: "None. Errata and nits only: brief paths (E1), vacuous r=3 case (N1), loose 4^r budget (N2), imported h now exact (E3), brief paraphrase of (14) (E4), v_p(c)=1 scope of the eighth-root step (E5), replay-only benchmarks (N3)."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM — settles the pending K_qual gate at 21 with an exact 20/28 scenario, closes the imported-h gap and strengthens the weight-16 phase bound to t >= 315."
  audit_needed: "Independent geometric review of c6f0ed7 B4.3-B4.6 (support payment (10), bracket (11)-(12), uniform realization, total-space descent) before admitting the free Subspace edge."
  next_attack: "Write B4.3-B4.5 as an explicit lemma chain and test it on one curved exception, such as a quadric surface component in rank four, with computed conormal constraints and a rational Farkas certificate."
  deliverables_sha256:
    report: "attacks/wave-20/opus55_audit_w20_c6f0ed7_ef917bc_54988fc.md ceb9b0fd6b9a6ba07108b43466b9bfa9fa6c723fbb29aadffded22b8e2c5af29"
    verifier: "attacks/checks/opus55_audit_w20_c6f0ed7_ef917bc_54988fc_check.py 44c59b0ee17aa0f9d906782c04e3f4233558e9b4123adaffc0d1cea67aba8781"
    inbox: "wiki/inbox/*_opus55-w20-audit_vojta-subspace-sf-exp2-laguerre_*.md 43b064fd21b456fc82c330e94a16e6ec6ab8b30e77111ac14cd0b6340633bd41"
```
