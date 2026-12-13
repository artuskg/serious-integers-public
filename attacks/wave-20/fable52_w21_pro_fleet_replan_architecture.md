# Wave 21 Pro-fleet replan: one launch core, two branch tails

**Stage-B Tri-Family Strategic Vetting Relay · Fable 5.2 max, Conceptual & Structural Architect · 13 December 2026 · Gate C: 0/6 · Research leverage: HIGH (proposed, design only).** This memo replaces the 5 A / 5 B / 8 C / 4 Counter / 2 C→B split of the [earlier consensus](wave21_strategic_consensus_sol_fable_carbon.md) and the later [6 / 5 / 7 / 4 / 2 proposal](../coach_reviews/review_03_gpt_20261212.md#L657-L657). It gives 24 deep runs and 12 scouts for each of two branches. **Branch α** applies if the external Families 382–384 survive the kernel and cross-family audits. **Branch β** applies if they fail. Ten deep runs and six scouts are the same in both branches and can start before any audit returns. Nothing here is launched. No anchor moves, and no external premise receives credit.

**Five findings that change the earlier framing.**

1. **The printed constant decides what an external theorem can close.** The 41 statements split into 7 with no printed numeric constant, 16 of Ackermann type and 18 with fixed towers (§1.2a). A qualitative or computable theorem can close a file only in the first class. This agrees with two audits that landed tonight: [no direct closure of ten target files](carbon_w20_ultrab_seat1_audit_openai_vojta_zp_monodromy_0a7d702.md#L163-L177) even if Family 382 is granted, and [two conditional transfers out of 41](astra63_w20_41file_archive_closure_map_and_standalone.md#L3-L11). A third arrow proposed since, from the file `VojtaConjecture` to `PolynomialValues`, again ends in the first class ([errata row](ACTIVE_ERRATA.md#L109-L109), unchecked).
2. **The branch is not binary.** The external cohort has [one trunk and three chains](astra63_w20_hostile_audit_openai_math_382_384_0a7d702.md#L28-L42). Dedekind ERH needs only Adelic A.1. The abc and Vojta papers need A.1 and each other's preliminaries. Zilber–Pink and the period papers also need the monodromy chain. §2.1 therefore gives exact slot sets for the two split outcomes as well. The trunk [survived a deep audit by one family](ACTIVE_ERRATA.md#L99-L99) while this memo was written. The kernel build and a second family are still out.
3. **C1 gives no information on the critical line** (§1.2c), and [Lane 2 Round 12](astra63_w20_r12_online_artin_erh_and_green_tube.md#L49-L70) has shown that two signed models pass every subgroup, induced-line and self-square test in every finite tower. On the line the Artin and Dedekind files now need one arithmetic statement per $A_5$ field: nonnegative order of one degree-37 quotient. No slot recomputes cones or towers.
4. **The all-CM Lang–Silverman theorem rests on one explicit zero-free input.** That input was [audited as airtight at paper level](astra63_w20_guo_3b65a17_no_siegel_zero_hostile_audit.md#L3-L5) tonight. It excludes exceptional zeros with explicit constants, which is a very strong claim, and no reader outside the project families has reconstructed it. Branch α would supply it independently. Branch β keeps one deep run and one scout for an outside reconstruction, and one deep run on a split by the size of the discriminant that would remove the input from the elliptic CM blocks (§3, Bridge 3).
5. **The printed rational abc constant cannot be reached from the four-level cutoff by substitution** for any $n$ up to $10^{1\,000\,000}$ (§1.2d). The α slots on this target work inside the proof or on an independent route.

**Reading scope.** Working tree through commit `d8d3805`. I used the 41 files under `statements_only/statements_only/`, *PLAN.md* *(private archive)*, [STRENGTH_LEDGER.md](../../STRENGTH_LEDGER.md#L18-L23), [ACTIVE_ERRATA.md](ACTIVE_ERRATA.md#L82-L109), the reports named in the brief, the *Neon checklist* *(private archive)* and the *OpenAI* *(private archive)* and *Cinna* *(private archive)* registers. Beyond that list I consulted, and disclose here: the [41-file register](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L196-L250), the seven check notes beside the OpenAI register, the [hostile audit of the all-CM paper](opus55_w20_hostile_audit_ee7233d_all_cm_lang_silverman.md#L3-L3), the [triage of scouts S01–S12](astra63_w20_56pro_scouts_s01_s12_cherrypick_triage.md#L7-L20), the [audit of the second external repository](carbon_w20_ultrab_seat2_symq_duality_and_oai_backcatalog.md#L147-L161), a search of the [dihedral quartic CM report](astra63_w20_d4_nonnormal_quartic_cm_lang_silverman.md#L212-L212) for its use of the zero-free input, and the reports that landed while I was writing: the two audits of Families 382–384, the zero-free input audit, Lane 2 Round 12, the 41-file closure map, the triple-family audit of C1, A4 and Round 11, and Carbon Runs 12 and 13. Of those late reports I read the opening, the completion record and the sections cited below. Eleven more rows were added to the errata ledger after the first draft (rows 99 to 109). I read nine of them and none of the reports behind them. The slots they overtake are re-aimed from the errata rows alone, and each such result enters a slot as a statement to attack or as a fenced hypothesis. Rows 101 and 105 are hidden by the standing reading filter of this seat. I know them only by their commit subjects, Lane 2 Round 13 and an audit of the Hodge condition with three exports, and no slot is re-aimed on them. Two commits landed after the pin, `45c49e5` and `08a82ad`. Of those I used errata rows 106 to 109 only. All cited files are tracked at commit `08a82ad`. I did not open the parallel Astra and Carbon replan memos or their inbox cards, to keep the three seats independent, and I did not open any prompt or output directory.

## 0. Blueprint in twelve lines

1. **Fire now, whatever the audits say:** core scouts `K-S13`–`K-S18` and core deep runs `K-D01`–`K-D10` (§2.2).
2. **If all twelve scouts must go at once,** add `α-S19`–`α-S24`. They are implications from stated hypotheses and keep their value under β. The six β scouts are worthless under α.
3. **Lock each external chain separately** on its kernel build, its definition check and the audit of Adelic A.1 (§2.1). Then fire the six branch scouts and eight branch deep runs (Wave 1), and the last six deep runs after scout triage (Wave 2). The stagger is 10 / 8 / 6 in place of 3 × 8.
4. **Branch α spends nothing** on qualitative abc, Vojta, ERH or degree-only Zilber–Pink. The ERH consumer is a compile job, outside the fleet.
5. **Branch α allocation:** Lang–Silverman 7, Artin and Dedekind 5, abc constants 3, Zilber–Pink 3, uniformity lever and standalone files 4, synthesis 2.
6. **Branch β allocation:** Lang–Silverman 7, abc lanes 4, Artin and Dedekind 7, counter-tests 2, C→B bridges 2, Zilber–Pink 1, synthesis 1.
7. **Two levers carry most files in α:** a growth class for the external effectivity (16 Ackermann-type files) and one exponential level off the abc cutoff (the abc and Szpiro files).
8. **The off-line pole programme** (joint C1 statistic at $\beta=.795$, B-type coset counts, the $4/5$ barrier) is frozen in α and stays in β.
9. **Six hard roots** (`TorsionConjecture`, `SerreUniformityQuestion`, `BogomolovMiyaokaYau`, `ClassGroupsAndFields`, `ErdosSzemeredi`, `PolynomialValues`) get scouts first and share one contingent deep slot.
10. **Every deep slot has one stop rule** and at most one gating scout. A scout never attempts a proof, and a deep run never repeats a scout question.
11. **Expected closures in 48 hours** are stated in §2.6. Under α two files are within reach on paper and a few more depend on the levers. Under β none is, and the yield is class theorems and kill decisions.
12. **Standing gates stay in force:** Astra-first triage, inline statements in every prompt, authenticated pullback for any frame price, Gate C 0/6.

## 1. LOAD-BEARING PROVED

Only the statements in §1.1 are used as premises. Their tags are those of the cited audits. The items in §1.2 are derived in this memo and are unchecked.

### 1.1 Audited premises of the design

| Premise | Tag | Source |
|---|---|---|
| All three printed Lang–Silverman clauses hold for every abelian variety with all geometric simple factors CM, with $B=(2D)^{2\,684\,354\,560g^{10}}$, given the next row | [implication \| independent_audit \| class] | [Hostile audit](opus55_w20_hostile_audit_ee7233d_all_cm_lang_silverman.md#L90-L104) · [Carbon Run 10](carbon_w20_crossfamily_audit_ee7233d_a7e534a_e6018d0_ec77fdb.md#L207-L221) |
| $L(1,\chi_\Delta)\ge 1/(1000\log q)$ for every fundamental discriminant $\Delta=-q<0$, with no exceptional conductor | [theorem \| independent_audit \| class] | [Specialist audit](astra63_w20_guo_3b65a17_no_siegel_zero_hostile_audit.md#L345-L359) · [errata row](ACTIVE_ERRATA.md#L96-L96) |
| CM surfaces and mixtures of CM factors of dimension at most two, $B=(2D)^{1\,433\,600g^{8}}$. The cyclic and dihedral quartic blocks do not use the previous row. The [elliptic blocks do](astra63_w20_d4_nonnormal_quartic_cm_lang_silverman.md#L212-L212) | [theorem \| independent_audit \| class] | [Carbon Run 9](carbon_w20_crossfamily_audit_8180339_9efc32c_7a5f9af_16af57a.md#L190-L204) |
| A4: the three clauses for non-CM elliptic products under (A5), $B=(2D)^{100g\cdot 2^{48}g^{14}}$, given two cited inputs (the direction of the isogeny theorem and a height comparison at potentially multiplicative places). Covers integral $j$ of any height, fewer than $U$ poles, or bounded height with any kernel | [theorem \| independent_audit \| class] | [Coach 3, A4](../coach_reviews/review_03_gpt_20261212.md#L280-L338) · [Triple-family audit](opus55_w20_audit_c1_a4_l2r11_carbon_seat3.md#L110-L124) |
| C1: for $1/2<\beta<1$ a partner zero forces more than $c\log X$ poles or a close pole on the same twist, outside $O(X^{1+2d+\epsilon})$ pairs, $d=1-\beta$ | [theorem \| independent_audit \| class] | [Coach 3, C1](../coach_reviews/review_03_gpt_20261212.md#L11-L50) · [errata row](ACTIVE_ERRATA.md#L94-L94) |
| D1: signed-column padding gives a tight frame with unchanged marked image and an arbitrary apparent saving. A frame price needs a bounded-cost pullback to the original labels | [counterexample \| independent_audit \| class] | [Coach 3, D1](../coach_reviews/review_03_gpt_20261212.md#L340-L360) |
| Full reciprocity forces at least $r+1$ primitive twist poles and normalized mass at least $2^r$ at one conductor. A moving integral order-five spectrum survives all 149 observations | [implication \| independent_audit \| class] | [Carbon Run 12](carbon_w20_crossfamily_audit_c113d59_347437c_350a94c.md#L208-L222) |
| Over a fixed $A_5$ extension all 240 open join–meet quotients are entire iff one degree-37 quotient is. At a simple base zero 210 are regular. The models $W_1=(1,1,1,-1,0)$ and $W_2=(2,1,1,-2,1)$ pass every finite-tower test | [theorem \| independent_audit \| class] | [Round 12 §1.1](astra63_w20_r12_online_artin_erh_and_green_tube.md#L15-L48) · [Carbon Run 13](carbon_w20_crossfamily_audit_l4r8_s01s12_l2r12.md#L156-L170) |
| Under Dedekind ERH a prime-grid limit equals the negative mass $\sum_\gamma(-m_\gamma)_+/(1+\gamma^2)$ of a finite-image character. It is a vanishing criterion and gives no upper bound | [implication \| independent_audit \| class] | [Round 12 §2.3](astra63_w20_r12_online_artin_erh_and_green_tube.md#L300-L343) |
| The SC3 degree gap at level eight is at least $\tfrac58\log c-O(1)$. Rank-two mixed jets over the previous quadratic field pay at least $\tfrac14\log G-\tfrac12\log 2$ | [theorem \| independent_audit \| class] | [Lane 4 Round 8](astra63_w20_lane4_r8_jt14_bs03_width_sc3_and_53130.md#L303-L317) · [errata row](ACTIVE_ERRATA.md#L95-L95) |
| Signed window test at 41959: all surviving strip orders are positive and on the line iff $\liminf V_T\le B_0=11.663094790568\ldots$, with no GRH premise | [equivalence \| independent_audit \| instance] | *SC-04* *(private archive)* |
| Under RH for the top zeta, a pole of depth $j$ forces $\liminf M_T\ge j\,\mathrm{sinc}^2(1/4)>0.97j$ | [implication \| independent_audit \| class] | *OA-20* *(private archive)* |
| Covering bound $D_L-E_m-\log(2d)\le A_*\le D_L-E_m+\log(d/2)$, uniform in $m$. At depth two $A_*=(11m+4)D_L/(15m+4)+O(1)$, which is $45/61$ at $m=16$ | [theorem \| independent_audit \| class] | *OA-14* *(private archive)* · *check note* *(private archive)* |
| All twelve external headline results are unaudited in their dependencies, with no refutation. Rational abc and Dedekind ERH both rest on Adelic A.1(1–3) | [conjecture \| unchecked \| class] | [First-pass audit](astra63_w20_hostile_audit_openai_math_382_384_0a7d702.md#L3-L3) · [errata row](ACTIVE_ERRATA.md#L89-L89) |
| Adelic A.1(1–3) survives one deep audit, subject to ordinary spectral and network inputs. Replacing only the abc cutoff while keeping the separation schedule fails at $H=3(n+1)\ln K_n$ | [obstruction \| unchecked \| class] | [errata row](ACTIVE_ERRATA.md#L99-L99) |
| A Kodaira upgrade (A5+) of (A5) and a sharp Cauchy–Schwarz form close every $E/\mathbf Q$ modulo Szpiro. Mixed CM and non-CM products close for bounded heights, and for unbounded heights under (A5+) with adelic index at most $U$. On the degree-16 family all local Fourier sums cap at $H/(24p^2)$. Compact QM curves have no toric place and archimedean slopes of the wrong sign | [theorem \| unchecked \| class] | [errata row](ACTIVE_ERRATA.md#L103-L103) |
| The degree-37 order satisfies the exact four-point criterion $420R_{37}=3Q_2+4Q_3$. Three-point tests do not suffice | [theorem \| independent_audit \| class] | [errata row](ACTIVE_ERRATA.md#L100-L100) · [audit row](ACTIVE_ERRATA.md#L107-L107) |
| Six external papers close none of ten target files even if Family 382 is granted. Their effectivity is an unbounded proof search. Three results stand without Family 382: a geometric Lang statement, a Mumford–Tate normalizer proposition and a complex-to-$\bar{\mathbf Q}$ degree-sum reduction | [obstruction \| independent_audit \| universal] | [Carbon Ultra B Seat 1](carbon_w20_ultrab_seat1_audit_openai_vojta_zp_monodromy_0a7d702.md#L163-L177) · [errata row](ACTIVE_ERRATA.md#L93-L93) |
| Family 384 with the classical edge argument gives `ExtendedRiemannHypothesis`. Effective Vojta on explicit presentations gives all ten conjuncts of `SkolemPositivity` | [implication \| independent_audit \| class] | [Closure map](astra63_w20_41file_archive_closure_map_and_standalone.md#L267-L314) · [errata row](ACTIVE_ERRATA.md#L98-L98) |
| The external degree-sum bound gives the component shape of `FewOptimal` only under a dictionary, and no Ackermann, height or coefficient bound | [implication \| independent_audit \| class] | *OA-12* *(private archive)* · *OA-13* *(private archive)* |
| The registered implications leave 21 free and 28 printed generating files | [theorem \| independent_audit \| finite_test] | [Register](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L196-L250) · [Ledger](../../STRENGTH_LEDGER.md#L119-L119) |
| `ModelHeights` implies that every arithmetic-group orbit on a pure Hermitian domain is a `Subvariety`. The pure consumer has two open premises | [implication \| kernel_verified \| universal] | [External closure report](fable52_bedrock_w20_ext_p2p3_closure_cghart_olivier_forks_grogan_brasca_turchet.md#L1055-L1069) |
| Torsion subgroups with abelian action in a $K$-isogenous power $E^m$ have size at most $(dI)^{4m}$, independent of the isogeny degree. The bound is for torsion or finite subgroups only | [implication \| independent_audit \| class] | [Scout triage §1.1](astra63_w20_56pro_scouts_s01_s12_cherrypick_triage.md#L26-L40) · [Carbon Run 13](carbon_w20_crossfamily_audit_l4r8_s01s12_l2r12.md#L156-L170) |

### 1.2 Derived here

**(a) Constant census. PROVED-FULL [theorem | unchecked | finite_test].** A token scan of the 41 files for `ack`, `tower`, iterates and explicit exponentials, followed by reading each `Statement`, gives three classes.

- **N, no printed numeric constant (7):** `ArtinHolomorphy`, `DedekindConjecture`, `ExtendedRiemannHypothesis`, `PolynomialValues`, `SkolemPositivity`, `BogomolovMiyaokaYau`, `ShafarevichVarieties`. The last three ask for a constant or a computable function without a printed size.
- **A, Ackermann type (16):** `BombieriLangConjecture`, `BombieriLangHeights`, `BombieriLangHypersurface`, `EffectiveFaltings`, `EffectiveFaltingsCosets`, `EffectiveShafarevich`, `FourTermEquation`, `HeightConjecture`, `LangSilvermanConjecture`, `SharpMordellConjecture`, `TorsionConjecture`, `UniformBombieriLang`, `UniformMordellCount`, `UniformMordellCountSharp`, `ZilberPinkConjecture`, `ZilberPinkHeights`. The printed levels run from 6 to 32. `EffectiveFaltingsCosets` also prints two fixed exponentials.
- **T, fixed towers or explicit exponentials (18):** `AbcInequalityFields`, `AbcInequalityRationals`, `AbcInequalityRelative`, `ClassGroupsAndFields`, `EffectiveMordell`, `EffectiveMordellSharp`, `EffectiveRidout`, `EffectiveRoth`, `EffectiveSubspace`, `ErdosSzemeredi`, `FueterPolyaConjecture`, `FueterPolyaExplicit`, `MordellPlaneCurves`, `SerreUniformityQuestion`, `SkolemProblem`, `SzpiroConjecture`, `SzpiroConjectureSharp`, `VojtaConjecture`.

In class N a qualitative or computable theorem suffices. In class A what is missing is a growth class: any bound of a fixed primitive-recursive level below the printed one fits, provided it is uniform in the printed size parameter. In class T the printed numbers must be met. The approximation cluster prints single exponentials (`EffectiveRoth`, `EffectiveSubspace`), far below any tower cutoff. The two conditional transfers found by the closure map, `ExtendedRiemannHypothesis` and `SkolemPositivity`, are both in class N.

**(b) What (A5) excludes. PROVED-FULL [implication | unchecked | class].** In the notation of [A4](../coach_reviews/review_03_gpt_20261212.md#L280-L290), write $\ell_v=\log Nv/[F_i:\mathbf Q]$ at the finite poles of $j_i$, so $d_v=n_v\ell_v$. Put $R=\sum_v\ell_v$ and $H_{\rm pol}=\sum_v d_v\le H_i$. By Cauchy–Schwarz,
$$
 R^2=\Bigl(\sum_v\sqrt{\ell_v/n_v}\,\sqrt{\ell_vn_v}\Bigr)^2\le\Bigl(\sum_v d_v/n_v^2\Bigr)H_{\rm pol}.
$$
Hence (A5) holds whenever $R\ge(1+H_i)/\sqrt U$. Suppose (A5) fails. Then the archimedean part is below $(1+H_i)/U$ and every single pole carries less than $(1+H_i)/U$, so $H_{\rm pol}>(1-2/U)(1+H_i)$ and there are more than $U-2$ finite poles. For every $N_0$ the poles of multiplicity at most $N_0$ have radical below $N_0(1+H_i)/U$ and carry less than $N_0^2(1+H_i)/U$ of the height. With $N_0=\sqrt U$ the whole pole radical is below $2(1+H_i)/\sqrt U$. With $N_0=\sqrt U/2$ more than $(3/4-2/U)(1+H_i)$ of the height sits on poles of multiplicity above $\sqrt U/2$. So the regime A4 leaves open has **many poles, high multiplicities and a pole Szpiro ratio $H_{\rm pol}/R$ above $(\sqrt U/2)(1-2/U)$**, with $U=(2D)^{2^{24}g^7}$. A sharper Cauchy–Schwarz form with all Kodaira types landed from Carbon Ultra B Seat 5 while this was written (errata row 103, unchecked). I have not read that report, so the two derivations are independent.

**(c) C1 is void on the line. PROVED-FULL [implication | unchecked | instance].** C1 is stated for $1/2<\beta<1$ and excludes $O(X^{1+2d+\epsilon})$ pairs. The family of pairs, a prime $q\asymp X$ with a primitive character modulo $q$, has about $X^2/\log X$ members. As $\beta\to1/2$ the exponent $1+2d$ tends to 2, so the excluded set is no smaller than the family and no twist is guaranteed. The same holds for every sieve step whose exceptional exponent is $1+2d$ or larger.

**(d) The window between the two abc cutoffs. PROVED-FULL [implication | unchecked | instance].** The printed constant is $K_n=2^{2^{2^{12n+90}}}$ at $\varepsilon=1/(n+1)$, so triples with $\log c\le\log K_n<2^{2^{12n+90}}$ are free. The *formal external threshold* *(private archive)* is $H_*=2^{k^3}$, $k=2^{s^{50}}$, $s=2^{\lceil 64000/\tau\rceil}$ for $0<\tau<1/2$. Every admissible instance therefore has $s\ge2^{128001}$ and $k^3\ge2^{3\cdot2^{6\,400\,050}}$, and gives the printed shape only for triples with $\log c\ge 2^{k^3}$. The triples with $2^{2^{12n+90}}<\log c<2^{2^{3\cdot 2^{6400050}}}$ are covered by neither, for every $n$ with $12n+90<3\cdot2^{6\,400\,050}$, in particular for all $n\le10^{1\,000\,000}$. Trading $\varepsilon'$ for $\varepsilon$ cannot help, since it changes only which instance is used. This agrees with *OA-06* *(private archive)*, the existing guard `DS-02` and the [single active index](astra63_w20_41file_archive_closure_map_and_standalone.md#L36-L53) of the closure map. Reaching the printed constant needs $k^3\le2^{12n+90}$ inside the proof, which is one exponential level and a factor of about $2.7\cdot10^5$ in the top exponent. Lane 4 Round 9 has since located the forced level in the separation schedule (errata row 99, unchecked).

## 2. CONDITIONAL / PARTIAL / NUMERIC

Everything in this section is a proposed design. Each table row is a one-line contract. The prompt built from it must inline every statement it uses, under the *zero-external-reference rule* *(private archive)*.

### 2.1 Launch rule, locks and stagger

**Locks. CONDITIONAL [implication | unchecked | class].** A chain is locked in when its Lean solution passes the kernel build with no custom axiom, its comparator statement matches the standard definitions, and the cross-family audit of Adelic A.1(1–3) reports no gap. It is locked out on a failed build, an axiom, an unfaithful definition, or a refuted step in A.1 or in the chain's own argument. The [source scan](ACTIVE_ERRATA.md#L89-L89) found no custom axiom and the build is still running, so the first lock can come from the build and the definition check, well before 103,626 lines of TeX are read. State at the pin: A.1 has survived one deep audit by one family. The subject of commit `d8d3805` records a further audit of the Hodge condition, of items F.14 to G.9 and of three exports as surviving, and that subject is all I know of it. No chain is locked.

| Chain | Needs beyond A.1 | Slots switched in | Slots switched out |
|---|---|---|---|
| **E**, Dedekind ERH | Its analytic chain, with both inequalities for the same functional | `α-D11`, `α-D12` | `β-D17`–`β-D22` |
| **AV**, abc and Vojta | The abc preliminaries, the Vojta transport and its Appendix A | `α-D13`–`α-D17`, `α-D20`–`α-D22` | `β-D13`–`β-D16`, `β-D23`, `β-D24` |
| **Z**, Zilber–Pink | The monodromy chain and the uniform comparison | `α-D18`, `α-D19` | none |

**Slot sets by outcome, beyond the core.**

| Outcome | Deep slots 11–24 | Scouts 19–24 |
|---|---|---|
| **α**: E and AV in | `α-D11`–`α-D24` | `α-S19`–`α-S24` |
| **β**: A.1 out, or E and AV both out | `β-D11`–`β-D24` | `β-S19`–`β-S24` |
| E in, AV out | `α-D11`, `α-D12`, `α-D18`, `α-D19`, `α-D23`, `α-D24`, `β-D12`–`β-D16`, `β-D23`, `β-D24`, a second run of `K-D02` | `α-S22`, `α-S23`, `β-S20`, `β-S21`, `β-S23`, `β-S24` |
| AV in, E out | `α-D13`–`α-D17`, `α-D20`–`α-D22`, `β-D17`–`β-D22` | `α-S19`, `α-S20`, `α-S21`, `α-S24`, `β-S19`, `β-S22` |

If Z is locked out in a row that lists `α-D18` and `α-D19`, replace them by second runs of `K-D01` and `K-D03` with a different method prescribed.

**Stagger.** A web run cannot be steered once sent. Under the *steering protocol* *(private archive)* a new fact reaches the fleet only through the next unsent brief, so the order of sending is the only control.

| Step | When | Scouts | Deep runs |
|---|---|---|---|
| T0 | Now, before any lock | `K-S13`–`K-S18` | `K-D01`–`K-D10` |
| T1 | First lock, or the first reassessment after core-scout triage | The six branch scouts | α: `D11`, `D12`, `D13`, `D15`, `D16`, `D17`, `D18`, `D19`. β: `D11`, `D12`, `D13`, `D17`, `D18`, `D19`, `D20`, `D23` |
| T2 | After branch-scout triage and the first core returns | none | α: `D14`, `D20`, `D21`, `D22`, `D23`, `D24`. β: `D14`, `D15`, `D16`, `D21`, `D22`, `D24` |

If nothing is locked when T1 is due, send a hedge wave of four and four: `α-D11`, `α-D13`, `α-D15`, `α-D16` and `β-D11`, `β-D12`, `β-D13`, `β-D17`. The α four are implications from stated hypotheses and stay true under β. The β four are unconditional. Hold T2 for the lock. Slots freed by returning runs take, in order, a second turn of a run that hit no stop rule, then the fallback named in the tables. This 10 / 8 / 6 order departs from the *3 × 8 launch* *(private archive)* in the plan, because ten slots do not depend on the branch.

**Scout verdicts.** A scout returns one of `COUNTEREXAMPLE`, `REDUCTION`, `FIRST-FAILING-INEQUALITY` or `DISCARD`, with the deciding lines. Scouts run without Lean and without Mathlib.

### 2.2 Core: ten deep runs and six scouts, both branches

| ID | Anchor and file | Contract | Inline premises | Stop if |
|---|---|---|---|---|
| `K-D01` | GEOM · `LangSilvermanConjecture` | Pay the $C^2$ term of A4 for one cyclic isogeny of unbounded degree $C$ between non-CM elliptic curves with unrestricted heights, using the actual polarized kernel. The isogeny scales pole multiplicities placewise by $C^{\pm1}$, so the target can be diffuse when the source is not | A4 with its two cited inputs | A power of the height remains in the multiplier |
| `K-D02` | GEOM · same | Diffuse core, discriminant-heavy case. On the degree-16 family with $d_K\asymp H$ every local Fourier sum is reported to cap at $H/(24p^2)$. Pay through subfields instead. Split a point into its isotypic parts over the subfields (a norm dichotomy). Each part is a point on a twist over a smaller field, where the ramification of the ground field reappears as additive places, and the additive payment of Bridge 1 applies there. State the exact residual | A4 and the reported (A5+), both as hypotheses, §1.2b | Some isotypic part lives on a twist with no additive place, or a Szpiro-type input is used |
| `K-D03` | GEOM · same | Mixed CM and non-CM. A closure is reported for bounded heights and, for unbounded heights, under (A5+) with adelic index $I_i\le U$. Try to break it. Then remove the index hypothesis: bound $I_i$ in terms of $D$, or show that the mixed case needs an input of `SerreUniformityQuestion` type | The reported closure and the torsion bound with its guard, as statements to attack | Ramification of the endomorphism field is charged without a point |
| `K-D04` | GEOM · same, `HeightConjecture` | Geometrically simple non-CM surface of unbounded height. (a) One place with a rank-one torus and its abelian part. (b) The compact QM family, which has no toric place and an archimedean slope of the wrong sign: name the quantity that can pay | The reported bounded-source closure as a hypothesis | The estimate factors through an elliptic quotient or pays a field-dependent free constant |
| `K-D10` | GEOM · same | R29 route. An inequality paying $Z-D_M/6+4$ in the uncontrolled branch, and a pointwise trace estimate when both conjugate signs fail the $D/6$ overlap | The R29 inequality | The fixed Haar average still gives zero, or a non-small sum or difference is assumed with no torsion check |
| `K-D05` | ARTIN, DED · `ArtinHolomorphy`, `DedekindConjecture` | An unconditional upper estimate for the signed late-prime window at 41959: $V_T\le B_0+o(1)$ along a sequence $T\to\infty$, primes in $[e^{4T}/2,2e^{6T}]$, calibration $V_1=2.48147\ldots$ | SC-04 with $B_0$ | GRH for the quotient is used, or the argument also passes the abstract signed spectrum of SC-20 |
| `K-D06` | ARTIN, DED · same | The one failing pattern. At a simple base zero the degree-37 quotient fails only for $(m,z,w)=(1,-1,0)$ with $x,y\ge1$ and $x+y\in\{2,3\}$: the zeta of the quintic field does not vanish at a zero of the base zeta. Start from the exact four-point criterion $420R_{37}=3Q_2+4Q_3$ and prove $Q_2,Q_3\ge0$ for genuine quotients by an input that uses the Euler product, or name the first of the two that a signed model violates | Round 12 §1.1 and §1.2, the four-point criterion | The argument also applies to the inflated $W_1$ tower |
| `K-D07` | ARTIN, DED · same | Upper jaw on the line. With $E_a=E\mathbf Q(\zeta_{p^a})$, bound $\operatorname{ord}_\rho\zeta_{E_{3h}}-\operatorname{ord}_\rho\zeta_{E_h}$ polynomially in $h$ at a fixed point and compare with the forced increment $(j+1)p^D$ | OA-21, with reciprocity on the line as a named hypothesis | A fixed power of the conductor is lost (SC-23) |
| `K-D08` | Synthesis · ABC, GEOM, ARTIN | One slope inequality with three specializations: the depth-two covering exponent $(11m+4)/(15m+4)$, the rank cap of BS-20 and the Hankel bound $(T-r)m+\log I+rG_\infty\le rh$. Show that integrality and archimedean or projective choices give no slope gain and that only the index term pays | Lemma 16.3, the Hankel identity | Three different lattices are needed, or the D1 padding passes the proposed price |
| `K-D09` | ZP · `ZilberPinkConjecture`, `ZilberPinkHeights` | Pure premise: every `Special` set is a `Subvariety` under `ModelHeights`. The complex-to-$\bar{\mathbf Q}$ degree-sum reduction may be used as a tagged tool | The kernel-checked orbit statement | Optimal height bounds are used. They fail on $\{j=N\}$ in $Y(1)^3$ |

| ID | Question, 15 to 30 minutes | Gates | Decides |
|---|---|---|---|
| `K-S13` | Break test for the additive payment. For each Kodaira type of potentially good reduction, residue characteristics 2 and 3 included, compute the local height of twelve times a rational point and look for a type where the payment vanishes. Then one explicit curve over a ramified quadratic field that erases its additive places | `K-D02` | Whether Bridge 1 and the reported (A5+) survive small examples |
| `K-S14` | The compact QM family: with no toric place and an archimedean slope of the wrong sign, which quantity grows with the height, the discriminant of the endomorphism field, the level, or nothing? | `K-D04` | Which case of `K-D04` is first |
| `K-S15` | Is the adelic index $I$ of a non-CM elliptic curve bounded in terms of $D$ alone? If not, give the best known bound in $D$ and $H$ and the least degree of a common field for one $E^m$ and one CM block | `K-D03` | Whether the index hypothesis of the mixed closure can be removed |
| `K-S16` | Build a product over primes with unitary local factors that has a pole on the line at a simple base zero and reproduces the pattern of `K-D06`. Name the first arithmetic property of a genuine quotient that it violates | `K-D06` | Which arithmetic input can separate genuine quotients from signed models |
| `K-S17` | Forced growth against the zero-counting ceiling in three explicit towers: compare $(j+1)p^D$ with the Jensen bound for $\zeta_{E_{3h}}$ near a fixed point | `K-D07` | Whether any tower leaves room for a contradiction |
| `K-S18` | Lemma 16.3 no-gain test: recompute $45/61$, $11/15$ and the residual $1/61$ and locate the index term when the scalar 32 moves the index from 10 to 10240 | `K-D08` | Whether the common slope inequality has one lattice or three |

### 2.3 Branch α tail: fourteen deep runs and six scouts

The key column names the chain of §2.1 that the slot presupposes. No slot proves qualitative abc, Vojta, ERH or a degree-only Zilber–Pink statement.

| ID | Key | Anchor and files | Contract | Stop if |
|---|---|---|---|---|
| `α-D11` | E | ARTIN, DED · `ArtinHolomorphy`, `DedekindConjecture` | Under Dedekind ERH prove that the shrinking-threshold excess of the degree-37 character in the prime-grid identity tends to zero on the sparse base-zero grid. Start from the one-sided maximum of OA-20 | Only the averaged prime-excess estimate of Family 384 is used (OA-25), or the bound is a growth rate or a finite set of kernels |
| `α-D12` | E | ARTIN, DED · same | Run the Family 384 contradiction, $e(T)\le o(1)$ against $e(T)\gg\sqrt{\log m}$ on one admissible family, with the coefficients of a single Artin quotient in place of a Dedekind zeta. Name the first step that needs nonnegative coefficients or a genuine Euler factor | The test uses only connected Mumford–Tate equality or independence of odd zeta values (OA-32) |
| `α-D13` | AV | GEOM · `LangSilvermanConjecture` | Lang–Silverman for non-CM elliptic products over number fields from a weak Szpiro bound. A closure for curves over $\mathbf Q$ modulo Szpiro is reported and unchecked, and is not redone here. Extend it to fields of degree $D$ and to products: raise $U$ in A4 to the Ackermann level that the printed constant allows (Bridge 2). Then any uniform bound on the pole Szpiro ratio below that level closes the diffuse regime, together with the additive payment and the discriminant-heavy case of `K-D02` | The external Szpiro constant is not uniform over fields of fixed degree, or A4 does not scale in $U$ |
| `α-D14` | AV | GEOM · same, `HeightConjecture` | Lang–Silverman in dimension at least two from Vojta on the universal family: the sign of the comparison, the degree term $d(x)$ and the exceptional set. Gated by `α-S19` | Small points can lie in the exceptional set, or the degree term costs a power of the height |
| `α-D15` | AV | ABC · `AbcInequalityRationals` | Cutoff anatomy, after the reported schedule obstruction. Replacing the cutoff while keeping the separation schedule is reported to fail at $H=3(n+1)\ln K_n$, because the schedule needs $200\ln(\text{separation})\le\ln H$. Find a schedule that meets this at the printed height and still gives $k^3\le2^{12n+90}$ at the single active index, or prove that the method forces one more exponential | The new schedule only renames the cutoff. Then report which step forces the level |
| `α-D16` | AV | ABC · same, `SzpiroConjecture`, `SzpiroConjectureSharp` | Second route to an explicit constant. Prove the shared bound $\Delta(rP(r^4))<\tfrac{17}{16}\log r$ for the degree-154 form with an explicit exceptional set, keeping $r=67121$, and state which printed constant the internal chain then yields | The exceptional polynomial exists only through the external search, or the chain's own constant exceeds the printed tower |
| `α-D17` | AV | ABC · `AbcInequalityFields`, `AbcInequalityRelative`, `SzpiroConjectureSharp`, `VojtaConjecture` | Degree uniformity. Replace the loss $d^u(1+\delta)$, valid for every $u>0$ with unspecified $C_u$, by a fixed power of $\log d$, or prove that the method allows $\exp(\sqrt{\log d})$ | $C_u$ cannot be made explicit in $1/u$ |
| `α-D18` | Z | ZP · `ZilberPinkConjecture` | The dictionary between the external degree-sum statement and `FewOptimal`, then the growth class: a primitive-recursive bound below levels 22 and 26 | Only the component shape is recovered (OA-12) |
| `α-D19` | Z | ZP · `ZilberPinkHeights` | Heights and models. Coefficient and field-descent bounds for the special subvarieties, with $\{j=N\}$ in $Y(1)^3$ as the test case, towards levels 20 and 26 | A degree sum is the only input (OA-13) |
| `α-D20` | AV | Lever, curves · `UniformMordellCount`, `UniformMordellCountSharp`, `SharpMordellConjecture`, `EffectiveShafarevich`, `EffectiveMordell`, `EffectiveMordellSharp`, `MordellPlaneCurves` | Uniformity lever I. Pass from Vojta on a fixed curve to bounds uniform in the family, by the universal curve and Noetherian induction on exceptional loci, and count the induction primitive-recursively. Gated by `α-S21` | The exceptional locus is given only by proof search, with no bound on its degree |
| `α-D21` | AV | Lever, higher dimension · `EffectiveFaltings`, `EffectiveFaltingsCosets`, `BombieriLangConjecture`, `BombieriLangHeights`, `BombieriLangHypersurface`, `UniformBombieriLang`, `ShafarevichVarieties`, `HeightConjecture` | Uniformity lever II. The same for subvarieties of abelian varieties and for varieties of general type. The geometric Lang statement may be used as a tagged tool for the exceptional locus | Same as `α-D20` |
| `α-D22` | AV | Approximation cluster · `EffectiveSubspace`, `EffectiveRoth`, `EffectiveRidout`, `SkolemProblem`, `FueterPolyaExplicit`, `FueterPolyaConjecture`, `FourTermEquation` | Printed thresholds. A proof of the printed normal bound $4^r(r+1)^2(1+H)$ of `EffectiveSubspace` in every rank under effective truncated Vojta is reported and unchecked. Take it as a statement to check, and supply what its literal cutoff still lacks, a bound on the complexity of the exceptional set. The printed tower of `VojtaConjecture` already exceeds the printed single bound at one parameter, so the transfer must not pass through that tower. Compare the cutoffs with the single exponential of `EffectiveRoth` and with the towers in the consumers. For `FourTermEquation` the Wronskian route is reported to stop at slope 2, short of $7/4$. Keep the Newton-fan refinement and the septic filter. `SkolemPositivity` is not redone. Gated by `α-S20` | The derived cutoff exceeds the printed threshold of the consumer, or weak $p$-adic Schanuel is used for a uniform bound (OA-30) |
| `α-D23` | Any | Hard roots · `TorsionConjecture`, `SerreUniformityQuestion`, `BogomolovMiyaokaYau`, `ClassGroupsAndFields`, `ErdosSzemeredi`, `PolynomialValues` | One contingent run on the root for which `α-S22` or `α-S23` returns `REDUCTION` | No scout returns a reduction. Then the slot becomes a second run of `K-D02` |
| `α-D24` | A.1 | Synthesis · `LangSilvermanConjecture`, `DedekindConjecture` | Read Adelic A.1 and Lemma 16.3 as one place-by-place lattice comparison and apply it to Mordell–Weil lattices (the regulator clause) and to Heilbronn order lattices (`K-D07`) | The comparison loses $\log(2d)$ per place and no index term pays it |

| ID | Key | Question, 15 to 30 minutes | Gates |
|---|---|---|---|
| `α-S19` | AV | Does Vojta on the universal family give Lang–Silverman? Check the sign, the degree term $d(x)$ and whether small points can lie in the exceptional set | `α-D14` |
| `α-S20` | AV | Is there a direct linear route from effective Vojta to the printed Subspace threshold, and does OA-30 block every $p$-adic shortcut to `SkolemProblem`? | `α-D22` |
| `α-S21` | AV, Z | Can the unbounded proof search in the external effectivity be replaced by a primitive-recursive bound in one model case, a fixed curve of genus two? | `α-D20`, `α-D21`, `α-D18` |
| `α-S22` | Any | `TorsionConjecture` and `SerreUniformityQuestion`: does a truncated-counting form of Vojta give the printed polynomial torsion bound, and do the additive places and the CM compositum block it? `BogomolovMiyaokaYau`: the route from heights is reported blocked, because a Jacobian does not see separating nodes. Does Vojta on the moduli space of stable curves with its boundary divisor see them, and does the formal `VojtaConjecture` cover that pair? | `α-D23` |
| `α-S23` | Any | `ClassGroupsAndFields`, `ErdosSzemeredi`, `PolynomialValues`: the first case each that the barrier audits leave open. The 2-torsion of cubic class groups, to which primitive quartic fields are reported to reduce. Sum-product expansion above the reported Sidon thresholds. For `PolynomialValues` an arrow from the file `VojtaConjecture` is proposed and unchecked: does it use only the qualitative statement, so that chain AV would give the file as a third transfer? | `α-D23` |
| `α-S24` | AV | Try to break §1.2d: any admissible instance, rescaling of the triple or change of $\varepsilon$ that closes the window | `α-D15` |

### 2.4 Branch β tail: fourteen deep runs and six scouts

The β tail is the internal Wave-21 offensive after the results of this week. It keeps the [packet table](../coach_reviews/review_03_gpt_20261212.md#L669-L698) of the last review where a packet is still open. It drops B4, which Lane 4 Round 8 closed negatively, C5, which is Lab work after Rounds 11 and 12, and Counter 4, which the first scouts demoted. C6 and C7 become scouts.

| ID | Lane | Contract | Stop if |
|---|---|---|---|
| `β-D11` | GEOM · `LangSilvermanConjecture` | Outside reconstruction of the zero-free input. From an inline statement of the quadratic Frobenius minor, re-derive $L(1,\chi_{-q})\log q>0.002272$ and attack it. Treat the real sign and the class-specific extensions separately. List every theorem that uses the bound | An inequality of the chain fails for an explicit $q$, or the chain also passes for a modified Euler factor. Either is a kill packet for every consumer |
| `β-D12` | GEOM · same, `HeightConjecture` | The elliptic CM blocks without the zero-free input, by a split on the size of the discriminant $q$ (Bridge 3). If $q\le D^{A_0}$ the audited proof runs with $A_0$ absorbed in the printed exponent. If $q>D^{A_0}$ the class number is below $q^{1/A_0}$, $j$ is integral, and the height sits at the archimedean places of the few reduced forms with small leading coefficient. Prove the three clauses there, and pay an isogeny between two classes, of degree up to $\sqrt{q/3}$, by the placewise scaling of `K-D01`. Side question: `HeightConjecture` on the same curves (Bridge 4) | A bound on $q$ in terms of $D$ is needed in the second case, or an isogeny degree of size $\sqrt q$ enters the multiplier |
| `β-D13` | ABC, B1 | Bound $J_8^3J\min(r,s)$ by $p^{69/16-\delta}$ in a moving, multiple-repeat regime | Only the clean concordant zero slice or an average over lifted moduli is controlled |
| `β-D14` | ABC, B2 | On the four-way base save positive log mass in $\ell(r)$, including the middle large-square range. Use the square-factor budget of SC-10 and keep $r=67121$ | The rational minimizing line of Theorem O is the only new vector |
| `β-D15` | ABC, B3 | Merge the compulsory equalities of one actual multi-row cell and compute its narrowest active augmented minor with all costs and an authenticated pullback. The two-error determinant bound may be used as a tagged tool | Labels change by row, the BS-12 and BS-13 lower bound already spends the gain, or a cell statement still under audit is used as a premise |
| `β-D16` | ABC, B5 | A support-sensitive price for an authenticated moving integral frame, and the next step after Round 8: an integral jet-lattice basis on the mixed rows over the next field | The D1 padding survives, or iteration pays only the real LP price |
| `β-D17` | ARTIN, C1 | Bound the joint opposite-pole statistic on one maximal $C_r$ coset at $\beta=.795$ by $rX^{-\delta}$ | Fixed reflected jets alone suffice, or the count also admits the Round 9 interpolation |
| `β-D18` | ARTIN, C2 | A signed outside estimate on the moving mesh after unfolding Euler multiplication | The absolute extrapolation weights cost the whole power saving |
| `β-D19` | ARTIN, C3 | A saving against the boundary budget of Round 12 on the same projected functions. Bound the outer-boundary norm and the Green pole charge of the aligned numerator mean on one tube, using grouped restrictions | The only gain is the automatic factor $p^{-k(2\beta-1)}$, or a charge of the partner or of single twists is counted |
| `β-D20` | ARTIN, C4 | A numerator and reciprocal-jet estimate on the genuine polar set giving $\mu<.59$ at $.795$ | The two factors are bounded separately at the known convexity costs |
| `β-D21` | Counter 1 and 2 | One fixed original target for two mechanisms, with a separating witness in each direction and a positive metric estimate from genuine labels that excludes the covolume-one real quadratic family | Different domains, fields or marks do the separating, or anisotropy is the only input |
| `β-D22` | Counter 3 | An off-diagonal bound that separates the actual signed trace from a Rademacher model, from the virtual pole and from the square-supported counterfeit with a pole at $3/4$ | Sublinearity, a product detector or finite Hankel tests alone pass |
| `β-D23` | C→B 1 | Off-centre meromorphic transport with bounded integral coefficients before approximation, a nonzero growing derivative and an independent jet price | Fixed integer periods, a single-place approximate orbit or B1 sparsity without propagation is all it yields |
| `β-D24` | C→B 2 | One non-homological interior complement with genuine integral pullback, rank-$k$ angle and quotient cost. Hankel gap test: is $G_\infty\ge\eta\sqrt L$ on $2/5\le r/L\le499/1000$? | The BS-20 cap is the sole input, or admissible full blocks have $G_\infty=o(\sqrt L)$ |

| ID | Question, 15 to 30 minutes | Gates |
|---|---|---|
| `β-S19` | Probe the zero-free input. For explicit small $q$ compute both sides of the decisive margin, and try a completely multiplicative function with values $\pm1$ that satisfies every hypothesis used but is not a character | `β-D11` |
| `β-S20` | Hankel: can admissible full-rank blocks have $G_\infty=o(\sqrt L)$ in the near-square range? | `β-D24` |
| `β-S21` | SC-10 on one fixed degree-17 source: is there an arithmetic residual square-factor saving below $49/72$? | `β-D14` |
| `β-S22` | S09 follow-up: the signed helper over whole shift orbits, threshold $0.8087839361\ldots$ | `β-D17`, `β-D18` |
| `β-S23` | S06 and S07 follow-ups: the same-branch residual of the depth-two reciprocity, and the Smith spectrum | `β-D23` |
| `β-S24` | Frame gate: six decoys and the D1 padding against one proposed frame price | `β-D16` |

**Folded in from the external material.** These parts do not depend on Family 382 and are usable in β with their tags: the covering bound of Lemma 16.3 and the two-point gap identity (`K-D08`), the Hankel identity with its index term (`β-D24`), the two-error determinant bound (`β-D15`), the cone bounds for $A_5$ (`K-D06`), the complex-to-$\bar{\mathbf Q}$ degree-sum reduction (`K-D09`), and the dual-certificate format of the second repository for finite positivity claims (`β-D22`). Its hypercontractive tensorization does not transfer to cyclic unit groups, Gauss towers or signed windows. Under β the first fallback for any slot that stops early is `α-D13`, which is a new registered implication in either branch.

### 2.5 Coverage of the 41 files

**Reg**: R is a free generating file, R* generates only at the printed constants, D is derived by a registered rule. **Const**: the class of §1.2a. **Map**: the code of the [closure-map matrix](astra63_w20_41file_archive_closure_map_and_standalone.md#L267-L314), where E and V are conditional transfers, C leaves a numerical obligation, H needs a further hypothesis or dictionary, and O is untouched by the external cohort. A dash means no slot.

| # | File | Reg | Const | Map | Branch α | Branch β |
|---|---|---|---|---|---|---|
| 01 | `AbcInequalityFields` | D | T | C | `α-D15`, `α-D17` | – |
| 02 | `AbcInequalityRationals` | R* | T | C | `α-D15`, `α-D16`, `α-S24` | `β-D13`–`β-D16`, `β-D23`, `β-D24` |
| 03 | `AbcInequalityRelative` | R | T | H | `α-D17` | – |
| 04 | `ArtinHolomorphy` | R | N | H | `K-D05`–`K-D07`, `α-D11`, `α-D12` | `K-D05`–`K-D07`, `β-D17`–`β-D20` |
| 05 | `BogomolovMiyaokaYau` | R | N | O | `α-S22`, `α-D23` | – |
| 06 | `BombieriLangConjecture` | R* | A | H | `α-D21` | – |
| 07 | `BombieriLangHeights` | R | A | H | `α-D21` | – |
| 08 | `BombieriLangHypersurface` | D | A | H | `α-D21` | – |
| 09 | `ClassGroupsAndFields` | R | T | O | `α-S23`, `α-D23` | – |
| 10 | `DedekindConjecture` | D | N | H | `K-D05`–`K-D07`, `α-D11`, `α-D12`, `α-D24` | `K-D05`–`K-D07`, `β-D17`–`β-D20` |
| 11 | `EffectiveFaltings` | D | A | H | `α-D21` | – |
| 12 | `EffectiveFaltingsCosets` | R* | A | H | `α-D21` | – |
| 13 | `EffectiveMordell` | R* | T | C | `α-D20` | – |
| 14 | `EffectiveMordellSharp` | R | T | H | `α-D20` | – |
| 15 | `EffectiveRidout` | D | T | C | `α-D22` | – |
| 16 | `EffectiveRoth` | R* | T | C | `α-D22` | – |
| 17 | `EffectiveShafarevich` | R* | A | H | `α-D20` | – |
| 18 | `EffectiveSubspace` | R | T | H | `α-S20`, `α-D22` | – |
| 19 | `ErdosSzemeredi` | R | T | O | `α-S23`, `α-D23` | – |
| 20 | `ExtendedRiemannHypothesis` | R | N | E | Compile job, no slot | – |
| 21 | `FourTermEquation` | R | A | H | `α-D22` | – |
| 22 | `FueterPolyaConjecture` | D | T | H | `α-D22` | – |
| 23 | `FueterPolyaExplicit` | D | T | C | `α-D22` | – |
| 24 | `HeightConjecture` | R | A | H | `K-D04`, `α-D14`, `α-D21` | `K-D04`, `β-D12` |
| 25 | `LangSilvermanConjecture` | R | A | O | `K-D01`–`K-D04`, `K-D10`, `α-D13`, `α-D14`, `α-D24` | `K-D01`–`K-D04`, `K-D10`, `β-D11`, `β-D12` |
| 26 | `MordellPlaneCurves` | D | T | C | `α-D20` | – |
| 27 | `PolynomialValues` | R | N | H | `α-S23`, `α-D23` | – |
| 28 | `SerreUniformityQuestion` | R | T | H | `α-S22`, `α-D23` | – |
| 29 | `ShafarevichVarieties` | R | N | H | `α-D21` | – |
| 30 | `SharpMordellConjecture` | R | A | H | `α-D20` | – |
| 31 | `SkolemPositivity` | D | N | V | Paper transfer, no slot | – |
| 32 | `SkolemProblem` | D | T | C | `α-S20`, `α-D22` | – |
| 33 | `SzpiroConjecture` | D | T | C | `α-D16`, `α-D17` | – |
| 34 | `SzpiroConjectureSharp` | D | T | C | `α-D16`, `α-D17` | – |
| 35 | `TorsionConjecture` | R | A | H | `α-S22`, `α-D23` | – |
| 36 | `UniformBombieriLang` | R | A | H | `α-D21` | – |
| 37 | `UniformMordellCount` | D | A | C | `α-D20` | – |
| 38 | `UniformMordellCountSharp` | R* | A | H | `α-D20` | – |
| 39 | `VojtaConjecture` | R | T | H | `α-D17`, `α-D20`, `α-D21` | – |
| 40 | `ZilberPinkConjecture` | R | A | H | `K-D09`, `α-D18` | `K-D09` |
| 41 | `ZilberPinkHeights` | R | A | H | `K-D09`, `α-D19` | `K-D09` |

**Reading the table. [implication | unchecked | finite_test].** Under α every file is addressed: two by transfers outside the fleet, 33 by a deep slot, and the six hard roots by scouts with one contingent deep slot. Under β seven files have a slot and 34 wait for the anchors. The eleven C rows are in class T except `UniformMordellCount`. The E and V rows are in class N. Of the four O rows only `LangSilvermanConjecture` has an internal programme, which is why it takes seven slots in both branches. The other three O rows are hard roots, and the [barrier audit](ACTIVE_ERRATA.md#L104-L104) of this night closed the first bridges to each of them.

### 2.6 What 48 hours can deliver

**CONDITIONAL [conjecture | unchecked | class].** These are expectations of the design. None is a result.

- **α, within reach on paper:** `ExtendedRiemannHypothesis` through the consumer and the classical edge argument, and `SkolemPositivity` through effective Vojta. Both need kernel work outside the fleet before any credit. A third transfer, to `PolynomialValues`, is proposed and unchecked, and `α-S23` asks whether the qualitative statement suffices for it.
- **α, depends on a lever:** the Ackermann-type files of `α-D20` and `α-D21`. They move only if `α-S21` shows that the proof search can be replaced by a primitive-recursive bound. A positive answer makes them the main target of the next wave. A negative answer closes ten or more files to this route at once.
- **α, class theorems expected:** Lang–Silverman for all non-CM elliptic products (`K-D01`, `K-D02`, `α-D13`). The mixed CM and non-CM class is reported closed under an index hypothesis and is unchecked, so `K-D03` is a break test first and a class theorem second.
- **α, not expected:** `ArtinHolomorphy` and `DedekindConjecture`, since the sign on the line stays open even under ERH. Also Lang–Silverman in all dimensions, the printed tower for rational abc, the printed single exponentials of the approximation cluster, and the six hard roots.
- **β, no file closure expected.** The yield is class theorems for Lang–Silverman, a verdict from outside on the zero-free input or its removal from the elliptic CM blocks, at most one new lower bound on each of the B and C lanes, and kill decisions from the stop rules.
- **Both:** every return is triaged by Astra first, and nothing is promoted on a single family.

## 3. HUNCHES & UNEXPLORED BRIDGES

None of the seven bridges is used as a premise. Each names the slot that tests it. Statements marked as recalled were not checked against a source in this pass.

**Bridge 1. Inertial payment. HUNCH [conjecture | unchecked | class].** Let $v$ have residue characteristic above 3 and let $E$ have additive, potentially good reduction at $v$. Over an extension of ramification index $e\le6$ the curve has good reduction, and inertia acts on the special fibre through an automorphism $\sigma\ne1$. Points rational over the ground field reduce into $\ker(1-\sigma)$, which has at most four elements. Hence $[12]P$ reduces to the identity for every rational $P$, and its local height at $v$ is at least $\ell_v/6$ in the normalization of §1.2b. Let $T'$ be the sum of $\ell_v$ over these places. For $N$ rational points the average over ordered pairs of the local heights of the points $12\cdot(P_m-P_{m'})$ is at least $T'/6$ at these places and at least $-H_{\rm pol}/(12(N-1))$ at the poles, because the second Bernoulli kernel is positive definite off the diagonal. If $T'\ge H/13$ and the archimedean part is negligible, fourteen rational points cannot all have canonical height below $H/10^5$. The local step is classical: after multiplication by 12 a point lies on the identity component, where the local height is at least $\tfrac1{12}v(\Delta_{\min})\log Nv$. A curve with $T'\ge H/13$ has Szpiro ratio at most $11.5$, so this is the regime of the Hindry–Silverman theorem (recalled). What is open is the three-clause form with the printed constant, and the case where a ramified ground field erases the additive places and the Szpiro ratio over that field is large again. A payment of this kind for all eight Kodaira types is reported by Carbon Ultra B Seat 5 (errata row 103, unchecked, not read here). Tested by `K-S13`, carried by `K-D02`.

**Bridge 2. Ackermann room in the printed constant. HUNCH [conjecture | unchecked | class].** A4 fixes $U=(2D)^{2^{24}g^7}$ and every step of its proof is polynomial in $U$. The printed constant is $(2d)^{\operatorname{ack}(32,g)}$. Run with $U'=(2D)^{\operatorname{ack}(30,g)}$ the argument should still end below the printed exponent, and (A5) then fails only for a pole Szpiro ratio above $\sqrt{U'}/2$. The residual of the elliptic-product case would then be a weak Szpiro statement: some bound on that ratio by a function of $D$ and $g$ below the Ackermann level. A field abc bound of the printed shape gives more. Apply it to $j$, $1728-j$ and $1728$. At places of good reduction prime to 6 the zeros of $j$ have multiplicity divisible by 3 and those of $j-1728$ multiplicity divisible by 2, so the two zero radicals are at most $\tfrac56H+T'+O(1)$. With $\varepsilon\le1/100$ this gives $R+T'+D_F\ge H/6.4-C$, with $D_F$ the logarithmic root discriminant. In the diffuse regime $R$ is negligible, so $T'\ge H/13$ or $D_F\ge H/13$ once $H$ exceeds a multiple of the abc constant. The first case is Bridge 1 and the second is the norm dichotomy of `K-D02`. Carried by `α-D13`.

**Bridge 3. Three sources for the zero-free input. HUNCH [conjecture | unchecked | class].** The bound $L(1,\chi_{-q})\gg1/\log q$ would follow from the internal proof, from chain E through the quadratic field, and from chain AV through a uniform field abc bound, as the ledger records for relative abc. If two of the three stand, the all-CM theorem is safe. Under β only the first stands, and the statement is an explicit exclusion of exceptional zeros. That is the reason for `β-D11` and `β-S19`. The same audit extends the bound to a disk around $s=1$ for every Artin and Dedekind $L$-function. That extension is unchecked and does not reach the critical line.

A fourth route would remove the input where it matters most. Without it the theorem [becomes ineffective](opus55_w20_hostile_audit_ee7233d_all_cm_lang_silverman.md#L83-L83), and the blocks that need it are the elliptic ones. I take its role there to be a bound for $q$ by a power of $D$ through the class number, and I did not re-read the proof to confirm this. Split on the size of $q$ instead. If $q\le D^{A_0}$, the proof runs and the printed exponent absorbs $A_0$. If $q>D^{A_0}$, then the class number is at most $D<q^{1/A_0}$. Each prime up to $\sqrt q/2$ that splits or ramifies gives its own reduced form, so at most $D$ such primes exist. The invariant $j$ is integral and its conjugate at the principal form has size $e^{\pi\sqrt q}$, so the height is at least about $\pi\sqrt q/(12D)$ and sits at the archimedean places of the reduced forms with small leading coefficient. That is the concentrated regime at archimedean places. What remains is an isogeny between two classes, whose least degree is the leading coefficient of a reduced form and can reach $\sqrt{q/3}$. This is the situation of `K-D01` with integral $j$ and explicit multiplicities $\pi\sqrt q/a$, so the CM case is also the cleanest test of the mechanism of `K-D01`. A concept search of the Wave 20 reports, the reviews and the wiki pages found no earlier use of this split. Carried by `β-D12`.

**Bridge 4. `HeightConjecture` on CM elliptic curves. HUNCH [conjecture | unchecked | class].** For CM by the maximal order of discriminant $-q$ the stable Faltings height is $\tfrac14\log q+\tfrac12\frac{L'}{L}(1,\chi_{-q})+O(1)$, by the Chowla–Selberg formula and the functional equation (recalled). Over the Hilbert class field the root discriminant is $\sqrt q$. Where a model with good reduction everywhere exists over that field (recalled, for suitable $q$), the printed upper slope $g/2+e_n$ asks for $\frac{L'}{L}(1,\chi_{-q})\le\varepsilon\log q+C_\varepsilon$. A zero-free disk of radius $c/\log q$ gives only $O(\log q)$ with a large constant, and GRH gives $O(\log\log q)$. This instance sits strictly between the zero-free input and chain E. It is the cheapest test of whether `HeightConjecture` separates the branches. A side question for `K-D04` and `β-D12`.

**Bridge 5. Concentrated against diffuse. HUNCH [conjecture | unchecked | class].** On the three anchors with an internal programme the proved theorems cover configurations where a few places carry the weight. The open regimes have many small contributions of high multiplicity.

| Anchor | Concentrated, proved | Diffuse, open | What can pay |
|---|---|---|---|
| ABC | Clean slices with few repeats | Medium repeats and the middle large-square range of $\ell(r)$ | The index term $\log I$ of the Hankel block |
| GEOM | (A5): one large place, few poles or low multiplicities | More than $U-2$ poles with multiplicity above $\sqrt U/2$ | The isogeny degree $C$ and the additive radical $T'$ |
| ARTIN | A top zero of order one, and 210 of 240 quotients at simple base zeros | Compensated orders at multiple zeros, as in $W_1$ and $W_2$ | The top multiplicity $m$ and the negative mass of the prime-grid identity |

In each row the tests that work in the concentrated regime are positivity or pigeonhole tests, and they see nothing in the diffuse one. `K-D08` asks whether one slope inequality with one index term covers the three rows.

**Bridge 6. Ackermann levels and Noetherian induction. HUNCH [conjecture | unchecked | class].** The printed levels 6 to 32 look like the cost of effective Noetherian induction. Bounds for chains of polynomial ideals are primitive recursive in each fixed number of variables and of Ackermann type overall (recalled). If that is the calibration, the lever for class A is a degree bound for each step of an induction on exceptional loci, and no stronger external theorem is needed. Tested by `α-S21`, carried by `α-D20` and `α-D21`.

**Bridge 7. Adelic A.1 as a lattice comparison. HUNCH [conjecture | unchecked | class].** Lemma 16.3 loses at most $\log(2d)$, uniformly in the depth. If A.1 is the same statement place by place, its first uses inside the archive are the regulator clause of Lang–Silverman, a Mordell–Weil lattice against its saturation, and the order lattice of the Heilbronn character in a tower. Carried by `α-D24`, which needs chain E or AV only through A.1.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

This memo claims no new refutation and proposes no erratum row. The table records what the replan removes and on whose finding.

| Item removed from the fleet | Disposition | Source |
|---|---|---|
| Slots on CM-only Lang–Silverman | Closed on paper for every CM type | [Carbon Run 10](carbon_w20_crossfamily_audit_ee7233d_a7e534a_e6018d0_ec77fdb.md#L207-L221) |
| Packet B4, descent of a full integral jet map through both orientations | Closed negatively. The terminal depth is 6 and the level-eight hunch is refuted | [errata row](ACTIVE_ERRATA.md#L87-L87) |
| Counter 4, a finite-depth cusp relation against its Taylor substitute | Demoted. The Padé test buys no excess | [Scout triage](astra63_w20_56pro_scouts_s01_s12_cherrypick_triage.md#L7-L20) |
| Packet C5 and passive order-five fits at 41959 | A moving integral spectrum survives all 149 observations, and two line spectra of opposite central sign fit 152 measurements. Lab work only | [Round 12 §1.4](astra63_w20_r12_online_artin_erh_and_green_tube.md#L103-L160) |
| Cone, subgroup and self-square tests as sign tests | Passed by $W_1$ and $W_2$ in every finite tower | [Round 12 §1.2](astra63_w20_r12_online_artin_erh_and_green_tube.md#L49-L70) |
| C1 as an unconditional tool on the critical line | Void, §1.2c | This memo, unchecked |
| Reaching the printed abc constant by substitution in the external theorem | Impossible in the window of §1.2d | This memo, unchecked · *OA-06* *(private archive)* |
| Hypercontractive tensorization from the second external repository | Does not transfer to cyclic unit groups, Gauss towers, signed windows or `ErdosSzemeredi` | [Carbon Ultra B Seat 2](carbon_w20_ultrab_seat2_symq_duality_and_oai_backcatalog.md#L147-L161) |
| Direct closure of ten target files from six external papers | Refuted even if Family 382 is granted | [Carbon Ultra B Seat 1](carbon_w20_ultrab_seat1_audit_openai_vojta_zp_monodromy_0a7d702.md#L163-L177) |
| Weak $p$-adic Schanuel as a source of uniform Skolem bounds | It gives the conditional reduction only | *OA-30* *(private archive)* |
| Stacked systems (IV) and III(c), and the rest of the freeze list | Stay frozen | [Coach 3](../coach_reviews/review_03_gpt_20261212.md#L700-L700) |
| Local Fourier sums on the degree-16 family | Reported to cap at $H/(24p^2)$, which tends to zero. `K-D02` pays through subfields instead | [errata row](ACTIVE_ERRATA.md#L103-L103), unchecked |
| Archimedean payment as a general tool for potentially good reduction | On the compact QM family the known archimedean slopes have the wrong sign. The earlier contract of `β-D12` is withdrawn | [errata row](ACTIVE_ERRATA.md#L103-L103), unchecked |
| `BogomolovMiyaokaYau` from heights of Jacobians | Blocked. A Jacobian does not see separating nodes | [errata row](ACTIVE_ERRATA.md#L104-L104), unchecked |
| Three-point positivity tests for the degree-37 quotient | Refuted by $(3,2,2,-2,1)$. The exact criterion has four points | [errata row](ACTIVE_ERRATA.md#L100-L100) · [audit row](ACTIVE_ERRATA.md#L107-L107) |
| A new abc cutoff with the old separation schedule | Fails at $H=3(n+1)\ln K_n$ | [errata row](ACTIVE_ERRATA.md#L99-L99), unchecked |
| Local congruence sieves for `PolynomialValues`, and the Wronskian route for `FourTermEquation` | One explicit polynomial that is bounded below takes every residue to every modulus. The Wronskian slope stops at 2, short of $7/4$ | [errata row](ACTIVE_ERRATA.md#L107-L107), unchecked, with a [correction](ACTIVE_ERRATA.md#L109-L109) to the example |

**Two design ideas of this seat, rejected before writing. [obstruction | unchecked | class].**

- *Szpiro implies (A5).* False as stated. The zeros of $j$ and of $j-1728$ can absorb the radical, so a bounded Szpiro ratio does not bound the pole Szpiro ratio. The correct statement is the dichotomy of Bridge 2.
- *A core slot on `HeightConjecture` for potentially good reduction.* Dropped. For integral $j=N$ the printed slope needs a lower bound, by a fixed power of $N$, for the part of $N(N-1728)$ that is not a cube times a square. That is a statement of Hall type and as hard as abc. The CM instance is kept as Bridge 4.

## 5. DO-NOT-REDO & KILL CRITERIA

**Rules.**

- IF a prompt cites a result without stating it inline THEN do not send it.
- IF chain E is locked in THEN freeze `β-D17`–`β-D22` and every statistic at $\beta=.795$.
- IF chain AV is locked in THEN send no slot that proves qualitative abc, Vojta or a degree-only Zilber–Pink statement, and stop the B lanes.
- IF a sign argument on the line also applies to the inflated $W_1$ tower THEN it has not settled the degree-37 quotient.
- IF a slot proposes a frame price THEN require the pullback to the original labels first.
- IF a slope gain is claimed from integrality or from an archimedean or projective choice THEN reject it unless an index term pays for it.
- IF an abc constant is obtained by changing $\varepsilon$ in the external theorem THEN reject it.
- IF an abc separation schedule has $200\ln(\text{separation})>\ln H$ at the printed height THEN retire it, as [errata row 99](ACTIVE_ERRATA.md#L99-L99) directs.
- IF the all-CM theorem is cited THEN name the zero-free input with it.
- IF a cell statement is still under audit THEN use it as a hypothesis in the prompt and never as a premise of the return.
- IF a result carries the tag `unchecked` THEN use it only to be broken or as a fenced hypothesis, as the *permission map* *(private archive)* requires.
- IF a deep run would ask a scout question again THEN send its fallback.
- IF a deep run meets its stop rule THEN record the stop as its result and do not extend the run.

**Do not redo.** CM-only Lang–Silverman. `SkolemPositivity` from effective Vojta. Cone, subgroup and self-square tests in finite towers. The level-eight test of the SC3 hunch. Scouts S01, S03, S08, S10 and S12 without their reopening triggers. The ERH consumer inside the fleet. Passive order-five fits at 41959. Three-point positivity tests for the degree-37 quotient. Local Fourier sums on the degree-16 family. `BogomolovMiyaokaYau` from heights of Jacobians. Local congruence sieves for `PolynomialValues`. The reported closures for curves over $\mathbf Q$ modulo Szpiro and for mixed products, except as break tests.

**Premises at risk, for the four-hourly reassessment.**

| Premise | Status | Consumers | If it falls |
|---|---|---|---|
| The zero-free input | Audited inside the project only | The all-CM theorem and every elliptic CM block, hence the CM block of `K-D03` | The elliptic CM blocks become ineffective. Keep the cyclic and dihedral quartic blocks and send `β-D12` |
| The reported (A5+), mixed closure and bounded-source closure | Unchecked, one family, review pending | `K-D02`, `K-D03`, `K-D04`, `α-D13` | `K-S13` and `K-D03` attack them first. Each slot keeps the half that does not use them |
| The four-point criterion | Audited by one other family | `K-D06` | Return to the degree-37 order itself |
| Lane 2 Round 13 | Landed after the first draft and not read by this seat | `K-D05`–`K-D07`, `α-D11`, `β-D19` | Read it before building those prompts and re-aim any slot it overtakes |
| The two cited inputs of A4 | Recorded as open by the triple-family audit | `K-D01`, `K-D02`, `K-D10`, `α-D13` | Keep the bounded-height alternative only |
| Reciprocity on the line | A hypothesis | `K-D07`, `K-S17` | The slot stays conditional |
| Adelic A.1(1–3) | External. Survived one deep audit by one family. No kernel build yet | Every α-tail slot | Use the β row of §2.1 |
| The degree-37 reduction and the prime-grid identity | Audited by one other family | `K-D06`, `α-D11` | Return to the 240 quotients |
| §1.2 of this memo and Bridges 1 and 2 | Unchecked | Finding 1, `K-D02`, `α-D13`, `α-D15` | `K-S13` and `α-S24` are aimed at them |
| The split of Bridge 3 | Unchecked. The proof of the elliptic CM blocks was not re-read | `β-D12` | `β-D11` stays the only answer to a failure of the zero-free input |
| Effective Vojta gives `SkolemPositivity` | Audited, with the Newton-fan guard | `α-D22` | Keep the refinement |

## 6. Completion record

```yaml
completion_record:
  proved: "[theorem | unchecked | finite_test] Constant census of the 41 files: 7 without a printed numeric constant, 16 of Ackermann type, 18 with fixed towers. [implication | unchecked | class] Failure of (A5) forces more than U-2 finite poles, pole radical below 2(1+H)/sqrt(U) and pole Szpiro ratio above (sqrt(U)/2)(1-2/U). [implication | unchecked | instance] C1 excludes as many pairs as the family has when beta tends to 1/2. The four-level abc cutoff leaves an uncovered window for every n up to 10^1000000."
  open_assumptions: "Every slot is proposed and unsent. All claims of Families 382-384 remain unaccepted. The locks of section 2.1 wait for a kernel build, a definition check and a second audit of Adelic A.1. Bridges 1 to 7 are unproved. Statements marked as recalled were not checked against a source. Results behind errata rows 99 to 109 were taken from the errata rows only and enter slots as statements to attack or as fenced hypotheses. Lane 2 Round 13 was not read."
  hunches: "Additive places of potentially good reduction pay for the diffuse regime when their radical is at least H/13. The printed Lang-Silverman constant leaves room to raise U to an Ackermann level, so a weak Szpiro bound would close the elliptic-product residual. A split on the size of the discriminant q against a power of D would remove the zero-free input from the elliptic CM blocks. HeightConjecture on CM elliptic curves asks for L'/L(1,chi) <= eps log q + C. The printed Ackermann levels match effective Noetherian induction."
  refuted: "none new"
  do_not_redo: "IF chain E is locked in THEN freeze the off-line pole programme. IF chain AV is locked in THEN send no slot on qualitative abc, Vojta or degree-only Zilber-Pink. IF a sign argument also applies to the inflated W1 tower THEN it has not settled the degree-37 quotient. IF an abc constant comes from changing eps THEN reject it. IF a frame price has no pullback to the original labels THEN give no credit."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — a branch-independent core of ten deep runs and six scouts, exact slot sets for four audit outcomes, a 41-file slot map and five corrections to the earlier framing."
  audit_needed: "Check section 1.2 (a) to (d). Check the slot sets of section 2.1 against the dependency graph of the external cohort. Check the split of Bridge 3 against the proof of the elliptic CM blocks. Compare with the Astra and Carbon replans, which this seat did not read."
  next_attack: "Send K-S13 to K-S18 and K-D01 to K-D10, then lock chain E on the kernel build and the definition check."
  deliverables_sha256:
    report: "attacks/wave-20/fable52_w21_pro_fleet_replan_architecture.md eac60dd16e912109909f44420ccf355add035f1a73de8b7d5279e3065d332e84"
    verifier: "none"
    inbox: "wiki/inbox entry, agent fable52-w21, topic pro-fleet-replan 532c218e64e54ac77db338535fe07afc137119fad3bd1c0371c92e5921d22c68"
```

**Seal convention.** Replace the 64 hexadecimal characters on both the `report:` and `inbox:` lines by 64 zeros before hashing the UTF-8 LF bytes. No verifier script belongs to this memo. The census of §1.2a was a read-only token scan.
