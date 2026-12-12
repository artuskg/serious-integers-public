# Opus 5.5 cross-family audit of W18-6P3, the NoIntPairing closure of `93a61a9` and the R11 budgets of `f34eafd`

Pinned at `93a61a9`. This audit uses a fresh verifier for three tasks:

- It independently checks every load-bearing claim of the W18-6P3 web-UI response against the archive and against the blind Astra report `2d1dd84`.
- It audits every case of the `93a61a9` proof that the archive's integral Lang–Vojta clause implies `NoIntPairing`, and recomputes the resulting generating-set minima.
- It re-derives every intermediate budget inequality of the R11 arrow EffectiveSubspace ⇒ SkolemProblem from `f34eafd`. The sibling audit `ae5a16a` had left R11 QUALIFIED.

| Audited object | Scope | Items | VERIFIED | QUALIFIED | REFUTED |
|---|---|---:|---:|---:|---:|
| *W18-6P3* *(private archive)* | Moduli, torsion, Serre, Shafarevich and stabilization; the two polynomial pillars; the ABC/ERH boundary | 63 | 54 | 9 | 0 |
| [`93a61a9` NoIntPairing](astra_w18_fueter_nointpairing_polyval_and_serre.md) | Every case of the signed-pairing proof, the literal clause match and the register | 17 | 17 | 0 | 0 |
| [`f34eafd` R11](../wave-17/astra_w17_41file_deep_reduction_web.md) | Every intermediate budget of §§1.1–1.3 | 49 | 49 | 0 | 0 |

- **W18-6P3: 54 VERIFIED, 9 QUALIFIED, 0 REFUTED.** Each QUALIFIED claim imports a research-literature result, or a prior certificate, that this audit did not check against its source:
  - P3-18: the Wave-17 α dictionary.
  - P3-21: Pazuki's constant −2.08.
  - P3-23 and P3-27: the quadratic irrational-sector theorem.
  - P3-26: quadratic Fueter–Pólya.
  - P3-28: Bresciani.
  - P3-42: Bernays.
  - P3-54: the Granville–Stark obstruction, which needs Siegel's lower bound; `2d1dd84` supplies it.
  - P3-59: Mayle–Wang and Larson–Vaintrob.

  One slip is cosmetic: the fifth argument of `kappa41` is 1295, not 215 (P3-37).
- **`93a61a9`: VERIFIED** as a deduction from cited theorems. All 17 steps were audited.
  - FueterPolyaConjecture leaves both whole-file generating sets: **K_exact 29 → 28** and **K_qual 24 → 23**. Both minima were recomputed independently.
  - The proof covers non-squarefree leading forms, repeated factors and singular fibres at infinity, because only the generic-fibre type (g, r) enters.
  - The Xiao v1 counterexamples are exact.
- **`f34eafd` R11: VERIFIED** (upgraded from QUALIFIED).
  - All 49 intermediate budget items re-derive in exact integer or SymPy arithmetic, each with a mutation-sensitive check.
  - One slip is cosmetic (R11-37).
  - R12 is VERIFIED in `ae5a16a`, so the literal census **31 → 29** is now certified.
- **Verifier.** [`opus_audit_w18_6p3_fueter_and_r11_check.py`](../checks/opus_audit_w18_6p3_fueter_and_r11_check.py) has SHA-256 `1495be5ff8c34afd5054277735afb3f09915216b9aad84c5b4b13af162ca60a1`, 88,605 bytes and 1,786 lines.
  - All 9 stages pass in 1.60 s.
  - `--selftest` rejects 53/53 mutation controls in 0.27 s. They corrupt W18-6P3, `93a61a9` and R11 constants, one input digest, one archive literal, the register, the ledger, Gate C and the privacy scan. As a positive control, the unmutated report passes the ledger stage.
  - It runs no Lean, Lake or leanchecker command.

## 0. Custody, rules and HEAD drift

[computed] Every input matches its SHA-256 (stage `custody`). The tracked inputs are byte-identical to their blobs at the pin and unchanged at HEAD.

| Input | Path | Bytes | SHA-256 | Pinned as |
|---|---|---:|---|---|
| W18-6P3 response | `attacks/wave-18/private-response-archive/prompt_w18_6p3_response.md` | 47,360 | `a0e277dd7204cea911c1ec8634a8dbecae230803339e8eda75379f40674adad6` | untracked file on disk |
| W18-6P3 prompt | `attacks/wave-18/web_ui_prompts/prompt_w18_6p3_moduli_fueter_and_abc_erh_bridge.md` | 11,809 | `4ddab43cef43f5702be4fa2b13930f2de5fbedb8297f07c8eede57991ab0b399` | blob at the pin, from `bb76e67` |
| Astra blind report | `attacks/wave-18/astra_w18_granville_stark_fueter_polyval_and_moduli.md` | 50,671 | `dd642f132b63a7c6f87a9d283c7e0fbedd158674de24951629dee99bedcfef7a` | blob at the pin, from `2d1dd84` |
| Astra NoIntPairing report | `attacks/wave-18/astra_w18_fueter_nointpairing_polyval_and_serre.md` | 43,716 | `ff9637847c7ef226f0ce1b766ca466235de6be1e6ff48cdfa9ff792d6829f663` | blob at the pin, from `93a61a9` |
| Astra deep reduction web | `attacks/wave-17/astra_w17_41file_deep_reduction_web.md` | 74,356 | `81de2368731471f57db761bd19ce3be1b5bc60d68dae157108220ae6b07d69ae` | blob at the pin, from `f34eafd` |
| Statements-only archive | `attacks/wave-15r/statements_only.tar` | 346,624 | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` | untracked file on disk |
| Gate C ledger | `STRENGTH_LEDGER.md` | 14,319 | `a16da98fb81ba736f37cb24163740814f44b17dbb2ed2bab289c2df370bc0d24` | blob at the pin (rows 16–21 read) |

- **Rules kept.**
  - No `lean`, `lake` or `leanchecker` command was run, and `.lake` was not touched.
  - The sealed holdout `H1` was neither evaluated nor referenced. Commit `c995cb9` was not opened. Only rows 16–21 of the ledger were read, at the pin and in the working tree.
  - Nothing was committed, pushed, deleted or edited in a tracked file.
  - All Python ran as `uv run --offline --with sympy python3 -B`.
  - The archive is read in memory, and its 41 Lean members are never executed.
- **Timeline.**
  - `f34eafd` was committed at 01:49:47 (+07:00), and the W18-6P3 prompt `bb76e67` at 02:17:00.
  - `2d1dd84` was committed at 03:31:44.
  - The response file was last modified at 03:35:07, 3 min after `2d1dd84` and 26 min before the pin `93a61a9` (04:01:04).
  - [inferred] The web session had only its prompt and the archive. All three Astra commits are ancestors of the pin.
- **Archive links.** The tracked copy `statements_only/statements_only/` is byte-identical to the 41 archive members and unchanged since the pin (stage `archive`). Archive line links therefore point there.
- **HEAD drift.** HEAD is `39e59bb`, 17 commits past the pin. None of these commits changes an audited input. `STRENGTH_LEDGER.md` changed after the pin, but its rows 16–21 are unchanged in the working tree (stage `custody`). The commits are context only and are not adjudicated here:
  - `ae5a16a` is the sibling W18-6P1/6P2 audit. It verifies R12 and qualifies R11.
  - `af53b53`, `a2dfcc8`, `0d94629`, `8d84bc4`, `e55b0a5`, `9816652` and `39e59bb` are Wave 19 prompts and reports.
  - `83a5284` is Astra Frontier #9, and `aa5ad62` is Astra Frontier #12.
  - `c995cb9` is a Fable certification commit that also carries sealed-holdout material. It was not opened.
  - `e9e3f6a` and `776d4e8` are timestamp proofs.
  - `a345d3f` is Lean Module #95. Its archimedean identity $J_{q,d}=J_q^d$ is P3-19.
  - `422b460` and `46f55d9` are Astra Frontiers #11 and #13. Both claim K_qual = 22 through a separate BombieriLangHeights ⇒ BombieriLangConjecture arrow. Their K_exact = 28 agrees with this audit. The further step 23 → 22 is outside this brief and was not audited.
  - `0a754b3` is wiki pass v21. It records the audited Astra results (§1.4). Wiki lines were displayed only through a filter that drops every line mentioning the sealed holdout.

## 1. Key adjudications

### 1.1 `93a61a9`: the integral Lang–Vojta clause implies `NoIntPairing` (VERIFIED)

[derived] [computed] The proof splits on the smooth affine generic fibre of a primitive pencil. The split is exhaustive, and every branch closes:

1. **Collisions and primitivity.** Degrees at most two collide at $\pm w$ (NIP-01). A bijection forces $\mathbb Q(t)$ to be algebraically closed in $\mathbb Q(x,y)$: a finite cover would factor through the normal plane, and integral Hilbert irreducibility contradicts surjectivity onto $\mathbb Z$ (NIP-02). A polynomial section that is integral at one integer puts a Zariski-dense lattice coset on a polynomial curve (NIP-03). [93a61a9 L9–L13](astra_w18_fueter_nointpairing_polyval_and_serre.md#L9-L13)
2. **Log-hyperbolic fibres, $2g-2+r>0$.** Kawamata's addition theorem gives $\bar\kappa(U)\ge1$ (NIP-05). If $\bar\kappa(U)=1$, the log Iitaka fibration has a general member $R\simeq\mathbb P^1$ with two boundary points. $R$ meets $F$ once transversely, so $f|_R$ has degree one and $x,y$ are polynomials in $t$. Then $g=0$ and §1 gives a contradiction (NIP-06, NIP-07). [93a61a9 L17–L23](astra_w18_fueter_nointpairing_polyval_and_serre.md#L17-L23)
3. **The big case.** Otherwise $K_S+D+F$ is big, and $L-F/m$ stays big for large $m$. The cyclic cover $u^m=f-a$ then has log canonical divisor dominating $\pi^*(L-F/m)$ (NIP-08). The literal `LangVojtaGenerated` puts its integral triples on finitely many curves and points (NIP-09). Two coprime covers, together with $\mathbb Q[v^m]\cap\mathbb Q[v^n]=\mathbb Q[v^{mn}]$, give $f(P(w))=a+w$ with $P(0)$ integral, contradicting §1 (NIP-10). [93a61a9 L25–L29](astra_w18_fueter_nointpairing_polyval_and_serre.md#L25-L29)
4. **Types (0,1) and (0,2).** These close unconditionally:
   - The affine line case is NIP-11.
   - When conjugate punctures are exchanged over $\mathbb Q$, the real levels are unbounded and the residue field is real quadratic. Its norm-one units ≡ 1 modulo a denominator then give infinitely many integral points on one fibre (NIP-12).
   - For two rational punctures, Neumann–Norbury Theorem 1.1 gives $f=a+cU^mV_1^n$. A Galois swap of the factors is excluded by inert-prime parity (NIP-13). Otherwise the explicit two-point collision is an identity in $s$ (NIP-14). [93a61a9 L33–L56](astra_w18_fueter_nointpairing_polyval_and_serre.md#L33-L56)

The brief's edge cases resolve as follows:

- **Non-squarefree leading forms, repeated factors and singularities at infinity.** The leading form never enters the argument. The pencil is resolved at infinity before $F$, $D$ and the cover are chosen; "the possibly very singular pencil member on the original line at infinity has already been resolved" (L25). Only $(g,r)$ matters. This removes the squarefree-leading-form restriction of `2d1dd84` (L87). The Newton controls $x^3+y$ and $x^3-y^2$ (L60) show why the leading form alone cannot decide.
- **Literal match.** L27 matches `LangVojtaGenerated` and the off-boundary predicates at [BombieriLangConjecture 193–211](../../statements_only/statements_only/BombieriLangConjecture.lean#L193) as follows:
  - The boundary is cut out by equal-degree generators.
  - Three equal-power log pluricanonical sections with independent ratios give the valuation-ring predicate by properness.
  - Logarithmic parameters are used on boundary charts. Off the boundary, $dz$ is a unit times $d\log(z+c)$.
  - The model spreads out over a localization of $\mathbb Z$, with the inverted primes in the permitted finite set.
- **Generating sets.** The stage `nointpairing` re-implements the Horn closure from the 14 exact and 26 free whole-file rules plus the five clause rules:
  - The minimum falls from 29 to 28 (exact) and from 24 to 23 (exact plus free).
  - Exactly the singleton block {FueterPolyaConjecture} leaves.
  - PolynomialValues, EffectiveSubspace, BombieriLangConjecture and SerreUniformityQuestion remain generators.
  - FueterPolyaConjecture lies in the closure of the three premises but not of any two.
  - Deleting the new rule restores 29 and 24. Making it circular (FueterPolyaConjecture ⇒ signed) also restores them.
- **PolynomialValues.** Literally, `Statement = FewValues ∧ Sectors` with `Sectors = DegreeTwo ∧ SectorPacking`, and `FewValues` is an alias of `FewIfBelow` ([PolynomialValues 47–54](../../statements_only/statements_only/PolynomialValues.lean#L47)). Hence Statement ⇒ FewIfBelow ∧ DegreeTwo is literal. The converse needs DegreeTwo ⇒ SectorPacking, which imports the quadratic irrational-sector theorem (P3-23, P3-27). At the pin no other file derives either conjunct, so PolynomialValues stays a generator, as `93a61a9` itself says ([L160](astra_w18_fueter_nointpairing_polyval_and_serre.md#L160)).
- **Xiao v1.** The verifier checks both counterexamples exactly (NIP-17, stage `polyvalues`). On $(s^2,s^3)$, $F=(x^3-y^2)^2+x^2$ equals $s^4$ while $F_6=s^{12}$, so the step of Lemma 3.2 fails. $x^6+x^3y^2+y^4=(x^3+y^2/2)^2+3y^4/4$ is positive away from zero, squarefree and has $F_5=x^3y^2$, contradicting Lemma 5.3. Both are counterexamples to proof steps; Theorem 1.3 itself is not refuted. [93a61a9 L95–L99](astra_w18_fueter_nointpairing_polyval_and_serre.md#L95-L99)

The external inputs are Kawamata's addition formula (noncomplete source and base), Neumann–Norbury Theorem 1.1, integral Hilbert irreducibility on progressions, Kummer log ramification on a toroidal resolution, and Dirichlet's unit theorem. Neumann–Norbury Theorem 1.1, the simple-type classification with the Cassou-Noguès–Daigle completion, was read in the paper during this audit. All the inputs are listed in List A.

### 1.2 `f34eafd` R11: EffectiveSubspace ⇒ SkolemProblem at the printed cutoffs (upgraded to VERIFIED)

[read] [computed] The sibling audit read §1.3's intermediate budgets without re-deriving them, so it marked R11 QUALIFIED ([ae5a16a §1.3](opus_audit_w18_6p1_and_6p2.md#L56-L76)). Stage `r11` re-derives all 49 items, R11-01 to R11-49 (§4):

- **Universal inequalities** in $b\ge492$, $k\ge2$, $F\ge2$ or $s\ge446$ are proved by polynomial-shift certificates: substitute $v=v_0+u$ and check that every coefficient is nonnegative. Logarithms of logarithms are compared through the stated relaxations $\lg x\le x$ and $\lg x\le x/4$ ($x\ge16$).
- **Exponential comparisons** use base case plus ratio, e.g. $s^5\le2^s$ for $s\ge23$.
- **Finite literals** are read from the archive: R, T and B of SkolemProblem 95–100, `skolemPeriod` = P, the offset 490 and the seven-fold iterate.
- **Mutation sensitivity.** Each load-bearing constant has a selftest mutation that must fail:
  - $G_D$ with coefficient 1, and $Q=4^k(k+1)^2$;
  - $C=(10(k+1))^7$, and P without its factorial;
  - R with $(M+1)^F$, and the offset 0;
  - $2^b$ in place of $2^{32b^4}$, and $t+1=2^b$;
  - projection $U\mapsto U^2$, the final bound $T_2(b^6)$, and iterate 4.

**One cosmetic slip (R11-37).** Taking real or imaginary parts can double heights: $h(\Re w)=\log5=2h(w)$ for $w=(3+4i)/5$. The printed bound $2P\ell+(10(k+1))^8\ell+2$ nevertheless holds. It follows from the sharper intermediates $h_2(c)\le k(10(k+1))^6\ell+\lg k$ and $h_2(\eta)\le\ell-1$, the latter because $\eta^2=\alpha/\bar\alpha$. $U=T_2(b^6)$ absorbs even the doubled bound. With R12 (verified in `ae5a16a`), the register census is BASE 31, BASE+R11 30, BASE+R12 30 and both 29, recomputed in stage `nointpairing`. This certifies the literal drop 31 → 29. [f34eafd §1](../wave-17/astra_w17_41file_deep_reduction_web.md#L9-L56)

### 1.3 W18-6P3 against the blind Astra report `2d1dd84`

[derived] **Convergences.** The response and `2d1dd84` reach the following independently:

- the quadratic Serre residual and the rational-$j$ elimination (P3-11, P3-12; [2d1dd84 L129–L135](astra_w18_granville_stark_fueter_polyval_and_moduli.md#L129-L135));
- $\mathcal C=\mathbb Q^{\rm tr}(i)$ and the Lang–Silverman torsion bound (P3-05, P3-07; L121–L123);
- pure optimal finiteness and least hulls (P3-04; L142);
- the PolynomialValues clause structure (P3-23–P3-27; L103–L107);
- NoRatPairing through Bresciani, and the Vojta route (P3-28, P3-29; L64–L71);
- the 6912 height map, the zero-sum identity, the Hilbert class field relation and the degree-two field count (P3-49, P3-55, P3-57, P3-58; L15, L38, L56–L58).

[derived] **Differences.**

- **Zero-free interval.** 6P3's width $1/(1200C L_D^{E+2})$ is weaker than Astra's $(1-1/G(q),1)$ with $G(q)=5+H_R(q)/6$. Astra's argument avoids the $L'$ bound by using the positive zero sum. Both are valid.
- **Root discriminant.** 6P3's $\delta_F\le\frac12\log D+\log2$ is sharper than Astra's $r_L\le\log6+\frac12\log q+\frac23\log432$. It comes from λ lying in the ray class field modulo 2, which stage `abc` confirms for the nine class-number-one discriminants (P3-47).
- **Homogeneous case.** 6P3 settles homogeneous `NoIntPairing` unconditionally by Schur and Hensel. Astra excludes weighted-homogeneous polynomials under weak Bombieri–Lang (L95). `93a61a9` supersedes both.
- **Siegel input.** 6P3's Granville–Stark obstruction lacks the Siegel lower bound that Astra's L48 supplies (P3-54).
- **Mixed Zilber–Pink.** 6P3's transcendental line is weaker than Astra's mixed archive datum, which has uncountably many orbit cutouts against countably many integral cutouts (L144–L146).
- **`BoundedPencilSections`.** 6P3 correctly reports it absent from the archive. Astra traces it to Lean Module #89, where it is an implication with weak Bombieri–Lang in its antecedent, and proves that implication (L64).
- **Not in `2d1dd84`.** The CountSharp vacuity, Shafarevich height ⇒ count, the $E_J$ and Tate obstructions, the Tonelli identity, the signed finLogNorm formula, the Mayle–Wang benchmark, the $E_q$ family and the Cartan-normalizer remark. [2d1dd84 L1–L181](astra_w18_granville_stark_fueter_polyval_and_moduli.md#L1-L181)

### 1.4 Prior art in the wiki

[read] **Recorded before the pin.** Several verified W18-6P3 items were already in the wiki:

- **P3-36.** [B66](../../wiki/pages/10-verified-building-blocks.md#L455) gives $T_6(1000k^8+4)<\texttt{constantZero}(k)<T_6(1000k^8+5)$ and the `kappa41` exponents.
- **P3-10 and P3-11.** [B311](../../wiki/pages/10-verified-building-blocks.md#L1728) records the Serre threshold reductions.
- **P3-05.** [The TorsionCM paragraph](../../wiki/pages/03-diophantine-engine.md#L61) records $\mathbb Q^{\rm tr}(i)$.
- **P3-49.** [The field-abc section](../../wiki/pages/03-diophantine-engine.md#L117) records $h(j)\le6h(\lambda)+\log6912$.
- **P3-32.** [B281](../../wiki/pages/10-verified-building-blocks.md#L1608) and Lean #86 record the low-degree collisions.
- **Register rules.** P3-45 is the register rule R1, and P3-38 uses R10. P3-22's thickness is the node cokernel of [B395](../../wiki/pages/10-verified-building-blocks.md#L2114).

[read] **Recorded after the pin.** Wiki pass v21 (`0a754b3`) records the audited Astra results:

- [B420](../../wiki/pages/10-verified-building-blocks.md#L2216) states the `93a61a9` five-clause result and the 23/28 bases.
- [B405](../../wiki/pages/10-verified-building-blocks.md#L2154), [B433](../../wiki/pages/10-verified-building-blocks.md#L2284) and the [dependency summary](../../wiki/pages/01-dependency-graph.md#L60) keep R11 QUALIFIED, citing `ae5a16a`.
- [B417](../../wiki/pages/10-verified-building-blocks.md#L2202) records the interval of `2d1dd84`.
- [B426](../../wiki/pages/10-verified-building-blocks.md#L2256) states, from post-pin `422b460`, that Vojta gives both sector clauses of `PolynomialValues`. That claim is not audited here.
- The census in [B418](../../wiki/pages/10-verified-building-blocks.md#L2206) lists five audited Web 6 Pro runs and says that W18-6P3 is outside it.

**New in this audit.** There are three new items:

- the first claim-by-claim audit of W18-6P3;
- the independent case-by-case verification of the signed-pairing step and the 28/23 recount;
- the upgrade of R11 from QUALIFIED to VERIFIED, which certifies 31 → 29.

## 2. `93a61a9` NoIntPairing case ledger (17 steps)

[derived] [computed] Verdicts: **17 VERIFIED**. "Paper" marks a step re-derived by hand with its external input named.

| ID | Lines | Step | Verdict | Check | Evidence |
|---|---|---|---|---|---|
| NIP-01 | [L9](astra_w18_fueter_nointpairing_polyval_and_serre.md#L9) | Degrees 0–2 cannot biject $\mathbb Z^2\to\mathbb Z$: even part plus $dx+ey$ collides at $\pm w$ | **VERIFIED** | `check_degree_two` | [computed] 40 random rational quadratics collide at $\pm v$ with $b\cdot v=0$; also P3-32. |
| NIP-02 | [L11](astra_w18_fueter_nointpairing_polyval_and_serre.md#L11) | A bijection forces a primitive pencil; the generic fibre is smooth and geometrically integral | **VERIFIED** | paper | [derived] The integral closure of $\mathbb Q[t]$ lies in the normal ring $\mathbb Q[x,y]$, so the plane maps to the normalized cover; integral Hilbert irreducibility then contradicts degree > 1. |
| NIP-03 | [L13](astra_w18_fueter_nointpairing_polyval_and_serre.md#L13) | Integral-section obstruction: $f(P(t))=t$ with $P(t_0)\in\mathbb Z^2$ is impossible | **VERIFIED** | paper | [derived] $z\equiv z_0\pmod{MD_f}$ gives $f(z)\equiv t_0\pmod M$; injectivity gives $P(f(z))=z$ on a Zariski-dense coset inside a curve. |
| NIP-04 | [L17](astra_w18_fueter_nointpairing_polyval_and_serre.md#L17) | Surface lemma: for $2g-2+r>0$ either $K_S+D+F$ is big or a $\mathbb Q$-pencil with $f$ affine sweeps the plane, forcing $g=0$ | **VERIFIED** | paper | [derived] Proved by steps NIP-05 to NIP-07. |
| NIP-05 | [L19](astra_w18_fueter_nointpairing_polyval_and_serre.md#L19) | Kawamata's addition gives $\bar\kappa(U)\ge1+0$ for $U\to\mathbb G_m$ | **VERIFIED** | paper | [derived] General fibres are of type $(g,r)$ with $2g-2+r>0$, hence $\bar\kappa=1$; $\bar\kappa(\mathbb G_m)=0$; the theorem allows noncomplete source, base and fibre. |
| NIP-06 | [L20–L21](astra_w18_fueter_nointpairing_polyval_and_serre.md#L20-L21) | If $\bar\kappa(U)=1$, the log Iitaka fibration descends to $\mathbb Q$ and its general member has $L'\cdot R\le0$, so $R\simeq\mathbb P^1$ with two boundary points | **VERIFIED** | paper | [derived] Otherwise curve Riemann–Roch makes $L'$ big; adjunction gives $L'\cdot R=2g(R)-2+\#(R\cap D'_U)$, and the unit $f-a$ needs a zero and a pole. |
| NIP-07 | [L22–L23](astra_w18_fueter_nointpairing_polyval_and_serre.md#L22-L23) | $F$ is horizontal; $R$ meets $F$ once transversely; $f\vert_R$ has degree one; $x,y\in\mathbb Q[t]$ on $R$; $g=0$ | **VERIFIED** | paper | [derived] For $g>0$, fibre components of a rational ruling are rational; for $g=0$, $r\ge3$ and two residues give a nonconstant ratio on $F$. The polynomial ruling yields the §1 obstruction. |
| NIP-08 | [L25](astra_w18_fueter_nointpairing_polyval_and_serre.md#L25) | Big case: $u^m=f-a$ is of log general type for large $m$ | **VERIFIED** | paper | [derived] The upstairs log canonical divisor is the pullback of $K_S+D+F$ (Kummer chart, toroidal subdivision); removing the ramification fibre leaves at least $\pi^*(L-F/m)$, which is big. |
| NIP-09 | [L27](astra_w18_fueter_nointpairing_polyval_and_serre.md#L27) | The literal `LangVojtaGenerated` confines the integral triples to finitely many curves and points | **VERIFIED** | `check_archive` | [read] [BombieriLangConjecture 193–211](../../statements_only/statements_only/BombieriLangConjecture.lean#L193) and the guard at line 205; the matching is spelled out in §1.1. |
| NIP-10 | [L29](astra_w18_fueter_nointpairing_polyval_and_serre.md#L29) | Two coprime covers give $P$ with $f(P(w))=a+w$ and $P(0)$ integral | **VERIFIED** | `check_covers` | [computed] $\mathbb Q[v^m]\cap\mathbb Q[v^n]=\mathbb Q[v^{mn}]$ for coprime $(m,n)$; it fails for $(2,4)$. [derived] Thin images of degree > 1; nonpolynomial rational functions are integral at finitely many integers. |
| NIP-11 | [L33–L35](astra_w18_fueter_nointpairing_polyval_and_serre.md#L33-L35) | Only $(0,1)$ and $(0,2)$ remain; one place gives $\mathbb A^1_{\mathbb Q}$ and a polynomial section | **VERIFIED** | paper | [derived] The complementary types are exactly $2g-2+r\le0$ with $r\ge1$. |
| NIP-12 | [L37–L39](astra_w18_fueter_nointpairing_polyval_and_serre.md#L37-L39) | Exchanged punctures: real levels are unbounded, $K$ is real quadratic, and units ≡ 1 mod $N$ give infinitely many integral points | **VERIFIED** | `check_unit_trick` | [computed] $\varepsilon=3+2\sqrt2$ gives four distinct integral points of a model Laurent pair; a norm $-1$ unit fails. [derived] Galois descent via $\sigma(u)=u^{-1}$. |
| NIP-13 | [L41–L47](astra_w18_fueter_nointpairing_polyval_and_serre.md#L41-L47) | Two rational punctures: Neumann–Norbury gives $f=a+cU^mV_1^n$; a Galois swap of the factors is excluded by inert-prime parity | **VERIFIED** | `check_inert_parity` | [read] Neumann–Norbury Theorem 1.1, read in the paper. [computed] $x^2-2(y+x^3)^2$ never has odd 3-adic valuation; the split prime 7 fails. |
| NIP-14 | [L49–L56](astra_w18_fueter_nointpairing_polyval_and_serre.md#L49-L56) | The points $(s^nu_0,v_0)$ and $(u_0,(s^m[A(s^nu_0)v_0+C(s^nu_0)]-C(u_0))/A(u_0))$ have equal $f$ and differ for $s^n\ne1$ | **VERIFIED** | `check_collision` | [computed] Symbolic identity for generic quadratic $A,C$ and $(m,n)\in\{(2,3),(3,5),(1,2),(1,1)\}$; both points pass through $(u_0,v_0)$ at $s=1$; swapping the exponents breaks it. |
| NIP-15 | [L3](astra_w18_fueter_nointpairing_polyval_and_serre.md#L3), [L60](astra_w18_fueter_nointpairing_polyval_and_serre.md#L60) | Every leading form is covered: non-squarefree, repeated factors, singular pencil members at infinity | **VERIFIED** | paper | [derived] Only the resolved generic-fibre type $(g,r)$ enters. The squarefree restriction of 2d1dd84 L87 is unnecessary. |
| NIP-16 | [L151](astra_w18_fueter_nointpairing_polyval_and_serre.md#L151), [L162](astra_w18_fueter_nointpairing_polyval_and_serre.md#L162) | FueterPolyaConjecture leaves both sets: K_exact 29 → 28 and K_qual 24 → 23 | **VERIFIED** | `check_register` | [computed] Independent recount (§1.1); the three premises are each necessary; census 31/30/30/29/26 for `f34eafd`. |
| NIP-17 | [L95–L99](astra_w18_fueter_nointpairing_polyval_and_serre.md#L95-L99) | The Xiao v1 counterexamples to Lemmas 3.2 and 5.3 | **VERIFIED** | `check_xiao` | [computed] $F(s^2,s^3)=s^4$ with $F_6=s^{12}$; $x^6+x^3y^2+y^4$ is a sum of squares, squarefree, $F_5=x^3y^2$. [read] arXiv 2310.20021v1. Theorem 1.3 is not refuted. |

## 3. W18-6P3 claim ledger (63 claims)

[computed] **Tally.** 63 W18-6P3 claims: 54 VERIFIED, 9 QUALIFIED, 0 REFUTED. Line ranges refer to the response; the line holding an external link is not quoted.

| ID | Lines | Claim | Verdict | Check | Evidence and adjudication |
|---|---|---|---|---|---|
| P3-01 | *L44* *(private archive)* | `ZilberPinkConjecture.Statement` is the four-part conjunction of pure and mixed, qualitative and effective assertions | **VERIFIED** | `check_archive` | [read] [ZP 311](../../statements_only/statements_only/ZilberPinkConjecture.lean#L311) is exactly that conjunction. |
| P3-02 | *L46–L55* *(private archive)* | `ZilberPinkHeights` contains mixed assertions; the source selects Λ, θ and integral cutouts, while the target quantifies over every admissible Γ, complex cutouts and the weight `ack 26 (δ+s+1)` | **VERIFIED** | `check_archive` | [read] [ZPH 393](../../statements_only/statements_only/ZilberPinkHeights.lean#L393) includes the mixed `Models.Heights`; [ZP 306](../../statements_only/statements_only/ZilberPinkConjecture.lean#L306) prints `ack 26 (δ + s + 1)`. Same reading as 2d1dd84 L142. |
| P3-03 | *L57–L74* *(private archive)* | The line $y=tx$, $t$ transcendental, has no nonzero defining polynomial over $\overline{\mathbb Q}$; a selected congruence subgroup need not lie in every prescribed Γ; neither is a counterexample | **VERIFIED** | paper | [derived] The coefficient of $z^k$ is $\sum_{i+j=k}a_{ij}t^j$. 2d1dd84 L144–L146 gives a stronger in-archive obstruction. |
| P3-04 | *L76–L83* *(private archive)* | `ModelHeights` gives finiteness of optimal subvarieties and least special hulls, but not `WellDefined` or the printed effective bounds | **VERIFIED** | `check_archive` | [read] [ZPH 245–248, 290–294](../../statements_only/statements_only/ZilberPinkHeights.lean#L245): `ModelBound` at $e=1$ yields `FewOptimal`, whose last conjunct is the least special set; `Optimal V V` holds since nothing lies strictly between. |
| P3-05 | *L87–L103* *(private archive)* | The `IsCM` scalars form exactly $\mathbb Q^{\rm tr}(i)$ | **VERIFIED** | `check_archive` | [derived] The witness is unique; $(x+c(x))/2$ and $(x-c(x))/(2i)$ are totally real; $u-iv$ witnesses $u+iv$. Prior art: wiki page 03, 2d1dd84 L121. |
| P3-06 | *L105–L113* *(private archive)* | The first `TorsionCM` set is $A(K\mathbb Q^{\rm tr}(i))_{\rm tors}$; `CMFieldProperties` holds; the geometric bound gives the $K$-rational bound at the same constant | **VERIFIED** | `check_archive` | [read] [Torsion 70–75](../../statements_only/statements_only/TorsionConjecture.lean#L70): $K$-automorphisms fixing all `IsCM` scalars; the second conjunct counts $K$-points; a CM field's conjugation commutes with every embedding. |
| P3-07 | *L115–L123* *(private archive)* | `HeightGap` at $\Gamma=A(K)_{\rm tors}$, $r=T=0$ gives $\lvert A(K)_{\rm tors}\rvert\le(2[K:\mathbb Q])^{\mathrm{ack}(32,\dim A)}$ | **VERIFIED** | `check_archive` | [read] [LS 352–359](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352): the count of $\{P\in\Gamma:\hat h(P)\le0\}$ is at most $B\cdot1^0$; torsion has canonical height 0. Same as 2d1dd84 L123. |
| P3-08 | *L125–L142* *(private archive)* | $\mathrm{ack}(32,1)>\mathrm{ack}(6,10)$, so the printed target $(\mathrm{ack}(6,g+9)d)^{\mathrm{ack}(6,g+9)}$ is not reached by comparing constants | **VERIFIED** | `check_ackermann` | [computed] Mathlib `ack` closed forms and $\mathrm{ack}(m+1,n)\ge\mathrm{ack}(m,n+1)$ on a table; $\mathrm{ack}(32,1)\ge\mathrm{ack}(6,27)>\mathrm{ack}(6,10)$. |
| P3-09 | *L146–L157* *(private archive)* | Printed constants $c=2^{2^{2^{20}}}$, $R=2^{2^{161}}$ and $T_d(D)$ | **VERIFIED** | `check_serre` | [read] [Serre 71, 104–110](../../statements_only/statements_only/SerreUniformityQuestion.lean#L71). |
| P3-10 | *L159–L170* *(private archive)* | `LargeImageAbove(c)` gives `StrongUniformity` and `SerreUniformity` for $d\ge3$; the rational clause gives $d=1$ | **VERIFIED** | `check_serre` | [computed] $252500\cdot2^d+8>2^{20}+4d$ for $3\le d<80$, after which the left side doubles; $360d^2+13\ge21$. Prior art: wiki B311. |
| P3-11 | *L171–L179* *(private archive)* | For $d=2$, $1010008<2^{20}$ and the residual is $T_2(D)<p\le16c$, $p\nmid D$ | **VERIFIED** | `check_serre` | [computed] $252500\cdot4+8=1010008<1048576$. Same interval as 2d1dd84 L129–L131. |
| P3-12 | *L181–L194* *(private archive)* | A quadratic-field curve with rational $j$ has full image in the residual range | **VERIFIED** | `check_rational_j` | [computed] For $p=5,7$: $[\mathrm{GL}_2,\mathrm{GL}_2]=\mathrm{SL}_2$ and $\mathrm{SL}_2(\mathbb F_p)$ is perfect. [derived] Twist of $E_0/\mathbb Q$, index ≤ 2 twice, $F\ne\mathbb Q(\sqrt{p^*})$ since $p\nmid D_F$. Same as 2d1dd84 L135. |
| P3-13 | *L196–L200* *(private archive)* | $y^2=x^3-x$ gives rational CM points on $X_{\rm ns}^+(p)$ for infinitely many $p\equiv3\pmod4$, so point-count shortcuts fail | **VERIFIED** | `check_cm_curve` | [computed] $a_p=0$ exactly when $p\equiv3\pmod4$, for $p<200$. [derived] CM by $\mathbb Z[i]$ with $p$ inert puts the image in the nonsplit Cartan normalizer. |
| P3-14 | *L202–L210* *(private archive)* | Over quadratic fields the `Count` bound $\mathrm{ack}(11,g+7)$ is below the `Model` trigger $\mathrm{ack}(18,g+5)$ | **VERIFIED** | `check_ackermann` | [read] [CountSharp 90–91, 101–111](../../statements_only/statements_only/UniformMordellCountSharp.lean#L90). [computed] $\mathrm{ack}(18,g+5)\ge\mathrm{ack}(11,g+12)>\mathrm{ack}(11,g+7)$. |
| P3-15 | *L212–L243* *(private archive)* | `ShafarevichVarieties`: Szpiro ⇒ Count with $G_{\rm count}(q)=G(q)+q+8$ | **VERIFIED** | `check_shafarevich` | [computed] $k^2(2^{k+1}e^H+1)^{k+1}\le e^{20k^2H}$; $\binom{n+d-1}{d}\le2^{n+d}$; $20\cdot2^qk^2\le(2k)^{q+8}$. The $k^3$ count of the absolute normalization also fits for $q\ge4$, so the witness does not depend on how `logHeight₁` is normalized. |
| P3-16 | *L245–L264* *(private archive)* | `EffectiveShafarevich` bounds the curves by $\exp(20Mk^3B)$, $M=(8g-7)(8g-6)/2$; the two files are not shown equivalent | **VERIFIED** | `check_shafarevich` | [read] [ES 93–100](../../statements_only/statements_only/EffectiveShafarevich.lean#L93). [computed] $M=\binom{8g-6}2$ monomials of degree ≤ $8g-8$. |
| P3-17 | *L268–L291* *(private archive)* | `InLogLattice` allows non-unit $u_{ji}$, and $\mathrm{finLogNorm}_w(\omega)=-(\log q)\sup_{\rm ext}\inf_O a_O(\omega)$ | **VERIFIED** | `check_archive` | [read] [LS 46–58, 75–84](../../statements_only/statements_only/LangSilvermanConjecture.lean#L46): the two `placeOrder` ratios cancel to $1/e$, so `normalizedLogAbs` is $-(v_{w'}(c)/e)\log q$; then sInf, ⨆ over O and ⨅ over extensions give the stated formula. |
| P3-18 | *L293–L302* *(private archive)* | If the Wave-17 invariant equals that sup–inf, stabilization gives $-r\,s_w(A)\log q$; `StableHeightWith` needs more | **QUALIFIED** | — | [read] Correctly stated as conditional, but the archive defines neither $\alpha_w$ nor $s_w(A)$ and the prior certificate was not supplied. The substitution is only as strong as that dictionary. |
| P3-19 | *L304–L311* *(private archive)* | Tonelli: $J_\sigma(\omega^{\boxtimes r})=J_\sigma(\omega)^r$ | **VERIFIED** | paper | [derived] Product measure on the $r$-fold product. Post-pin Lean Module #95 records $J_{q,d}=J_q^d$. |
| P3-20 | *L313–L322* *(private archive)* | $E_J$: $c_4=144J(J-1728)$, $c_6=1728J(J-1728)^2$, $\Delta=1728^2J^2(J-1728)^3$, $j=J$ | **VERIFIED** | `check_curves` | [computed] Exact Weierstrass invariants. |
| P3-21 | *L323–L329* *(private archive)* | $E_J$ is potentially good everywhere, yet $h_F(E_J)\ge\frac1{12}\log J-\frac12\log(1+\log J)-2.08\to\infty$ | **QUALIFIED** | `check_curves` | [derived] $j\in\mathbb Z$ gives potentially good reduction; divergence follows from Silverman's comparison $h_F=h(j)/12+O(\log(2+h(j)))$. The explicit −2.08 is Pazuki's and was not re-derived. |
| P3-22 | *L331–L337* *(private archive)* | Tate curve $q=\pi^m$: $v(\Delta)=m$, $v(c_4)=0$, $v(j)=-m$; conductor exponent one | **VERIFIED** | `check_curves` | [computed] Truncated Tate series over $\mathbb Q_3$, $m=1,\dots,4$. Matches the node cokernel of length $m$ (B395). |
| P3-23 | *L343–L352* *(private archive)* | `PolynomialValues.Statement ⇔ FewIfBelow ∧ DegreeTwo` | **QUALIFIED** | `check_archive` | [read] [PolynomialValues 47–54](../../statements_only/statements_only/PolynomialValues.lean#L47): ⇒ is literal. ⇐ needs DegreeTwo ⇒ SectorPacking, which imports the irrational-sector theorem (P3-27). 2d1dd84 L107 reaches the same equivalence. |
| P3-24 | *L354* *(private archive)* | `DegreeTwo` has an arbitrary-degree real input polynomial on every positive-angle sector | **VERIFIED** | `check_archive` | [read] [PolynomialValues 41–43](../../statements_only/statements_only/PolynomialValues.lean#L41). |
| P3-25 | *L356–L366* *(private archive)* | `FewIfBelow ⇒ NotOntoNat` | **VERIFIED** | paper | [derived] An onto map is bounded below; $M+1\le CM/\sqrt{\log M}$ fails for large $M$. Same as 2d1dd84 L77. |
| P3-26 | *L368–L379* *(private archive)* | `DegreeTwo ⇒ PairingUnique` via the quadrant and quadratic Fueter–Pólya | **QUALIFIED** | — | [read] $\mathbb Z^2\cap\mathrm{sector}(0,\pi/2)=\mathbb N^2$. The classification of quadratic real bijections $\mathbb N^2\to\mathbb N$ is imported, as in 2d1dd84 L77. |
| P3-27 | *L380* *(private archive)* | `DegreeTwo ⇒ SectorPacking` via $[0,\arctan\alpha]$ and the exclusion of quadratic packings on irrational sectors | **QUALIFIED** | — | [read] [PolynomialValues 29–31](../../statements_only/statements_only/PolynomialValues.lean#L29). The theorem is imported. 6P3 names Sury–Vsemirnov but links a Nathanson paper. 2d1dd84 L106 cites Gjaldbæk and Sury–Vsemirnov and adds the rational-coefficient step that 6P3 only asserts. |
| P3-28 | *L384–L389* *(private archive)* | `BombieriLangConjecture ⇒ NoRatPairing` through Bresciani's theorem and the literal general-type interface | **QUALIFIED** | `check_archive` | [read] [BL 91–108](../../statements_only/statements_only/BombieriLangConjecture.lean#L91): independent pluricanonical ratios over every number field. Bresciani's hypotheses were not checked here. 2d1dd84 L64–L71 gives the same arrow. |
| P3-29 | *L391–L419* *(private archive)* | Vojta at $A=K_X$, $D=0$, $\epsilon=\frac12$, $k=F=\mathbb Q$, $r=1$ gives weak Bombieri–Lang for general-type surfaces | **VERIFIED** | `check_archive` | [read] [Vojta 322–356, 384–386](../../statements_only/statements_only/VojtaConjecture.lean#L322): needs only $K$ canonical, $D$ normal crossings, $A$ big; logRoot of $\mathbb Q$ is 0, so $h_K\le2C$ off $Z$. [derived] Kodaira and Northcott. The NoRatPairing step inherits P3-28. Same as 2d1dd84 L71. |
| P3-30 | *L421–L429* *(private archive)* | `BoundedPencilSections` is not in the archive; `Count` bounds the sections of a genus ≥ 2 family over $U\subseteq\mathbb A^1_F$ by $\mathrm{ack}(11,g+[F:\mathbb Q]+5)$ | **VERIFIED** | `check_archive` | [computed] No member contains the name. [derived] $U(F)$ is cofinite, so a fibre avoids all pairwise equalizers. 2d1dd84 L64 traces the name to Lean Module #89. |
| P3-31 | *L431–L435* *(private archive)* | $(y^2=x^3-2)\times\mathbb P^1$ has infinitely many constant sections; $(3,5)$ is non-torsion | **VERIFIED** | `check_pencil_curve` | [computed] $25\nmid108$; $x(2P)=129/100\notin\mathbb Z$, so Nagell–Lutz excludes torsion. |
| P3-32 | *L439–L447* *(private archive)* | Every rational polynomial of degree ≤ 2 collides at $v,-v$ with $b\cdot v=0$ | **VERIFIED** | `check_degree_two` | [computed] 40 random rational quadratics. Prior art: Lean #86 (B281). |
| P3-33 | *L449–L465* *(private archive)* | No homogeneous $F$ of degree ≥ 1, nor an integral constant translate, bijects $\mathbb Z^2\to\mathbb Z$ | **VERIFIED** | `check_schur` | [computed] For $X^3+2$, a prime with a simple root, lifted to $p^3$. [derived] $F(pu,pv)=F(a,1)$ forces $pv=1$; a rational translate is integral since $F(0,0)=0$. |
| P3-34 | *L467–L469* *(private archive)* | The residual is non-homogeneous of degree ≥ 3 with two positive-degree homogeneous parts | **VERIFIED** | paper | [derived] The complement of P3-32 and P3-33. `93a61a9` closes it under integral Lang–Vojta (§2). |
| P3-35 | *L473–L479* *(private archive)* | `FueterPolyaExplicit`: $x^n+3y^n$ is injective on $\mathbb Q^2$ for odd $n\ge T_6(421)$ | **VERIFIED** | `check_archive` | [read] [FPE 11–17](../../statements_only/statements_only/FueterPolyaExplicit.lean#L11). |
| P3-36 | *L481–L489* *(private archive)* | $\texttt{comparisonConstantDiagonal}(r)\ge2^r$ and $\texttt{constantZero}(k)\ge T_6(1000k^8+4)>T_6(421)$ | **VERIFIED** | `check_terms_const` | [computed] $E\ge(2r^2)^{r^2}\ge2^r$. [derived] $\texttt{auxiliaryConstant}(m)\ge T_2(m)$ with $m\ge T_4(1000k^8+4)$. Prior art: B66. |
| P3-37 | *L491–L499* *(private archive)* | The first summand of `termsConst` reaches `kappa41(1, 9, 1, 143, 215)` ≥ constantZero(positive) | **VERIFIED** | `check_terms_const` | [computed] The literal fifth argument is $2\cdot3^2\cdot2^2\cdot6\cdot3-1=1295$; 6P3 dropped the factor $n+R+1=6$. Cosmetic, since $\texttt{kappa41}\ge\texttt{constantZero}(\texttt{blockSize}(\cdot))$ for every $u$. |
| P3-38 | *L501–L505* *(private archive)* | `termsConst` $>T_6(421)$, so odd $n>24+2\,\texttt{termsConst}$ satisfy the explicit theorem: the printed `RatInjective` | **VERIFIED** | `check_archive` | [read] [FueterPolyaConjecture 272–277](../../statements_only/statements_only/FueterPolyaConjecture.lean#L272). [derived] Uses R10. Prior art: `termsConst` ≥ $T_8(99082)$ (#78/#89). |
| P3-39 | *L507–L511* *(private archive)* | Ordinary three-term ABC does not replace the four-variable premise for $a^n+3b^n-c^n-3d^n$ | **VERIFIED** | paper | [derived] Splitting creates an intermediate sum with uncontrolled prime support. This is a statement about one method only. |
| P3-40 | *L513* *(private archive)* | Under PolynomialValues, Bombieri–Lang or Vojta, and EffectiveSubspace, the Fueter–Pólya file reduces to `NoIntPairing` | **VERIFIED** | `check_register` | [computed] Matches the register: POLY gives pairing and notOnto, SUBSPACE the printed power, LANG and Vojta the rational clause. It inherits P3-26 and P3-28. Same as 2d1dd84 L97. |
| P3-41 | *L517–L523* *(private archive)* | A bounded-below rational quadratic has PSD quadratic part and linear part vanishing on its kernel; ranks 0 and 1 give $O(\sqrt N)$ values | **VERIFIED** | paper | [derived] Completing the square. Same as 2d1dd84 L111. |
| P3-42 | *L525–L539* *(private archive)* | In rank two, $4aq=N((2ax+by)+sy\sqrt{-\delta})$ and Bernays gives $O(N/\sqrt{\log N})$ values | **QUALIFIED** | `check_norm_identity` | [computed] The norm identity. Bernays' theorem and the injection into principal norm-form values are cited and sketched. 2d1dd84 L111–L115 gives an explicit binary form. |
| P3-43 | *L541–L545* *(private archive)* | Growth $f\ge c\lVert z\rVert^\delta-C$, $\delta>2$, gives $O(N^{2/\delta})$ inputs; the bound transfers to $q(P,Q)$ | **VERIFIED** | paper | [derived] Lattice points in a ball of radius $O(N^{1/\delta})$; the values of $q(P,Q)$ are values of $q$. |
| P3-44 | *L547–L552* *(private archive)* | Pell gives infinite fibres; $x^2+(y-x^m)^2$ has degree $2m$, value $k^2$ at $(k,k^m)$ and the sums of two squares as values; fibre bounds do not count fibres | **VERIFIED** | `check_pell_shear` | [computed] Pell orbit; degrees and values; value sets agree up to 100. Same examples as 93a61a9 L101. |
| P3-45 | *L556–L573* *(private archive)* | `AbcInequalityRelative ⇒ AbcInequalityFields` at all printed constants | **VERIFIED** | `check_relative_fields` | [read] [Relative 28–57](../../statements_only/statements_only/AbcInequalityRelative.lean#L28), [Fields 58–78](../../statements_only/statements_only/AbcInequalityFields.lean#L58). [computed] $A\ge B$; $E_t\le C_t$. This is register rule R1. |
| P3-46 | *L577–L597* *(private archive)* | Fields: $C=2^{2^{131072}}$, $E=2^{16384}$; Relative: $C=2^{2^{10368}}$, $E=2^{60}$ | **VERIFIED** | `check_abc_constants` | [computed] $2^{16}\cdot2$, $2^{13}\cdot2$ and $4096^{864}=2^{10368}$ under right-associated `^`. |
| P3-47 | *L601–L616* *(private archive)* | λ lies in the ray class field mod 2; $[F:\mathbb Q]\le12h_D\le48D$; $\delta_F\le\frac12\log D+\log2$ | **VERIFIED** | `check_cm_rayclass` | [computed] For all nine class-number-one $D$ the sextic's factor degrees over $\mathbb Q(\sqrt{-D})$ equal $[k_{(2)}:k]\in\{1,2,3\}$; $\mathrm{disc}\,\mathbb Q(\lambda)=-2^4D^3$ for $D=11,19$; $h_D\le4D$ for $D<400$. [derived] Conductor–discriminant. General $D$ uses level-2 Shimura reciprocity. |
| P3-48 | *L618–L621* *(private archive)* | λ and 1 − λ are units away from 2, so $r_F(\lambda)\le\log2$ | **VERIFIED** | `check_lambda_j` | [computed] At $p=3,5,7$ every tested non-unit λ gives $v_p(j)<0$; λ = 2 gives 1728. |
| P3-49 | *L623–L629* *(private archive)* | Coefficient sums ≤ 6912 give $h(j)\le6h(\lambda)+\log6912$ and $h(j_D)\le100C L_D^E$ | **VERIFIED** | `check_hj_budget` | [computed] $256\cdot27=6912$; the coefficients are 29.2 (Fields) and 48.8 (Relative), both ≤ 100. Prior art: wiki page 03. |
| P3-50 | *L632–L642* *(private archive)* | For $D\ge16$, $\lvert j_D\rvert\ge e^{\pi\sqrt D}/16$ and $\log\lvert j_D\rvert\ge\sqrt D$ | **VERIFIED** | `check_j_lower` | [computed] $\lvert E_4-1\rvert<\frac12$ and $\prod(1+r^n)^{24}<2$ at $r=10^{-5}$; mpmath at 15 discriminants. |
| P3-51 | *L644–L652* *(private archive)* | $h_Dh(j_D)\ge\sqrt D$ and $L(1,\chi_{-D})=\pi h_D/\sqrt D\ge1/(100CL_D^E)$ | **VERIFIED** | `check_class_numbers` | [computed] The sum of $\log^+\lvert j\rvert$ over reduced forms is ≥ $\sqrt D$ for $D=23,31,47,71,163$. |
| P3-52 | *L654–L670* *(private archive)* | $\lvert L'(s)\rvert\le12a^2$ on $[1-1/a,1]$ and $1-\beta\ge1/(1200CL_D^{E+2})$ | **VERIFIED** | `check_lprime` | [computed] The margin is positive at $a=\log16$ and increasing; Hurwitz-zeta values at $D=19,23,43$; $\log D\le L_D$. |
| P3-53 | *L672–L678* *(private archive)* | For $D\in\{3,4,7,8,11,15\}$ the partial sums are nonnegative, so $L(s)>0$ for real $s>0$ | **VERIFIED** | `check_small_D` | [computed] These are exactly the negative fundamental discriminants below 16; $D=19$ fails. |
| P3-54 | *L680–L706* *(private archive)* | The Granville–Stark substitution fails: $(1+\log48D)^E/\log D\to\infty$; $h(\lambda_D)\le A\log D+B$ would suffice; Szpiro does not repair it | **QUALIFIED** | `check_obstruction` | [computed] The ratio grows. [derived] As written this is the growth of 6P3's own upper envelope. For the literal envelope one needs $[F:\mathbb Q]\ge2h_D$ and Siegel's ineffective $h_D\gg D^{1/4}$, supplied by 2d1dd84 L48. It obstructs the substitution, not the implication. |
| P3-55 | *L708–L738* *(private archive)* | $\sum\Re\frac1{1-\rho}=\frac12\log(D/\pi)-\frac\gamma2+\frac{L'}L(1)$; an off-line quartet contributes $O(T^{-2})$; a symmetric real quartic is a countermodel | **VERIFIED** | `check_zero_sum_quartet` | [computed] Gamma-factor derivative, quartet sum and $s\mapsto1-s$ symmetry; the Kronecker limit formula to $10^{-15}$ at $D=7,23,47$. Same identity as 2d1dd84 L38. |
| P3-56 | *L740–L748* *(private archive)* | ERH ⇒ Dirichlet GRH; ERH + Artin ⇒ GRH for nontrivial irreducible Artin factors | **VERIFIED** | paper | [derived] $\zeta_L=\prod L(s,\rho)^{\dim\rho}$ with entire factors cannot cancel a zero off the line. Same as 2d1dd84 L50. |
| P3-57 | *L750–L777* *(private archive)* | The count target needs arbitrarily small exponents; $\lvert\mathrm{Cl}(K)[\ell]\rvert\le1+(\ell-1)N_{d\ell}(\mathrm{rad}\lvert D_K\rvert)$; the EV exponent at $d=2$, $\ell=3$ is 1/3 > 1/4 | **VERIFIED** | `check_cl_ell` | [read] [ClassGroupsAndFields 104–106](../../statements_only/statements_only/ClassGroupsAndFields.lean#L104) counts fields whose ramified primes divide $m$. [computed] Index-ℓ subgroup counts on five groups; $\frac12-\frac16=\frac13$. Same as 2d1dd84 L58. |
| P3-58 | *L779–L784* *(private archive)* | $N_2(m)\le4\cdot2^{\omega(m)}\le4\cdot2^{2^{g+1}}m^{1/(g+1)}$ | **VERIFIED** | `check_n2` | [computed] Exact count for $m\le3000$. 2d1dd84 L56 has the sharper $2^{1+\omega(m)}$. |
| P3-59 | *L786–L796* *(private archive)* | Under ERH, Mayle–Wang gives surjectivity for $\ell>964\log\mathrm{rad}(2N_E)+5760$; Larson–Vaintrob leaves a CM-character alternative (L809) | **QUALIFIED** | — | [read] Both theorems are imported with their constants. The scope remark (the bound depends on the conductor) is correct. |
| P3-60 | *L798–L807* *(private archive)* | $E_q:y^2=x(x-1)(x-q)$ has $\Delta=16q^2(q-1)^2$, $c_4=16(q^2-q+1)$, $v_q(j)=-2$: non-CM with unbounded conductors | **VERIFIED** | `check_curves` | [computed] Exact invariants; $v_q(j)=-2$ at $q=5,7,11,13$. |
| P3-61 | *L809–L811* *(private archive)* | A nonsplit Cartan normalizer is absolutely irreducible with surjective determinant and order $2(\ell^2-1)<\lvert\mathrm{SL}_2(\mathbb F_\ell)\rvert$ | **VERIFIED** | `check_rational_j` | [computed] $2(p^2-1)<p(p^2-1)$ for $p=5,7$. [derived] For every $\ell>2$. |
| P3-62 | *L28–L36* *(private archive)* | The only new complete-file implication is Relative ⇒ Fields; the totals stay 29/26 if it is already counted | **VERIFIED** | `check_register` | [computed] Relative ⇒ Fields is R1 of the register, so 29/26 is the right reading in 6P3's context. At the pin the minima are 28 and 23. |
| P3-63 | *L813–L853* *(private archive)* | Gate C: no anchor is proved; Axiom D is undefined in the archive and the prompt | **VERIFIED** | `check_archive` | [read] The prompt names Axiom D only in its output template; no archive member declares it. The ledger's `AXD-DYADIC` lies outside both inputs. |

## 4. `f34eafd` R11 budget ledger (49 items)

[computed] Verdicts: **49 VERIFIED**. Each item cites its paragraph of §§1.1–1.3. $\lg=\log_2$, $b=k!+H+490\ge492$, $s=2k+F+440$, $V=T_2(b^{10})$.

| ID | Lines | Budget item | Verdict | Check | Re-derivation |
|---|---|---|---|---|---|
| R11-01 | [L17](../wave-17/astra_w17_41file_deep_reduction_web.md#L17) | Omitting a largest form at each place gives LHS ≤ $\exp(-(r+1)Dh(X))$ at parameter zero | **VERIFIED** | `r11_01` | [computed] Exact replay at every place for $3^n2^n+2^n3^n-2\cdot6^n=0$ and a four-term relation, $n\le5$. LHS·omitted·$H(X)^r=1$. The exponent $r+2$ fails. |
| R11-02 | [L17–L19](../wave-17/astra_w17_41file_deep_reduction_web.md#L17-L19) | List height ≤ $2rL$; normalized relation coefficients have $h_2\le4^r(r+1)^2(1/\log2+2rL)$ | **VERIFIED** | `r11_02` | [computed] $1/\log2<3/2$; $(r+1)L\le2rL$; heights after normalization ≤ $h(y)$. [read] EffectiveSubspace line 68. |
| R11-03 | [L19](../wave-17/astra_w17_41file_deep_reduction_web.md#L19) | Two-term exit: $nh_2(\alpha_i/\alpha_j)\le2L$ | **VERIFIED** | `r11_03` | [computed] $h(x^n)=nh(x)$ and $h(b/a)\le h(a)+h(b)$ on random rationals. |
| R11-04 | [L19](../wave-17/astra_w17_41file_deep_reduction_web.md#L19) | Small-height exit: $nh_2(\alpha_i/\alpha_j)\le h_2(X)$ | **VERIFIED** | `r11_04` | [computed] $h(a^n:b^n)=nh(a/b)$; heights are monotone under coordinate projection. |
| R11-05 | [L21](../wave-17/astra_w17_41file_deep_reduction_web.md#L21) | $h_2(\gamma)>1/G_D$, $G_D=2^{10(D+1)^2}$ | **VERIFIED** | `r11_05` | [computed] $\sum_{e\le D}e(2\cdot4^D+1)^{e+1}<2^{8(D+1)^2}\le G_D$ for $D\le60$; coefficients ≤ $4^D$. $G_D=2^{(D+1)^2}$ fails. |
| R11-06 | [L25](../wave-17/astra_w17_41file_deep_reduction_web.md#L25) | Nonzero roots have conjugates of modulus < $M+1$ | **VERIFIED** | `r11_06` | [computed] Cauchy bound on extremal and random companions. |
| R11-07 | [L25](../wave-17/astra_w17_41file_deep_reduction_web.md#L25) | The product of the nonzero roots is a nonzero integer of modulus ≤ $M$; support cost ≤ $F\log(M+1)$ | **VERIFIED** | `r11_07` | [computed] Trailing coefficient of $X^2g$ against the root product; $\mathrm{rad}(m)\le m\le M$. |
| R11-08 | [L25](../wave-17/astra_w17_41file_deep_reduction_web.md#L25) | $(e-1)\log(2M+2)$ per tower step, hence $J/\log2\le F(k^2+1)\ell$ | **VERIFIED** | `r11_08` | [computed] $\sum(e_i-1)=k(k-1)/2\le k^2+1$. |
| R11-09 | [L29](../wave-17/astra_w17_41file_deep_reduction_web.md#L29) | $\varphi(j)^2\ge j/2$, so a torsion quotient's order divides $P$ | **VERIFIED** | `r11_09` | [computed] All $j\le20000$, equality only at $j=2$; $j\le2F^2\le(2F)^{F+1}$. |
| R11-10 | [L31](../wave-17/astra_w17_41file_deep_reduction_web.md#L31) | Entries ≤ $(k+1)^k(M+1)^k$; integer right-hand side ≤ $(k(M+1))^{2k+1}$ | **VERIFIED** | `r11_10` | [computed] Worst-case recurrence $U_n=M\sum U_{n-i}$, $k\le12$. |
| R11-11 | [L31](../wave-17/astra_w17_41file_deep_reduction_web.md#L31) | Coefficient heights ≤ $(10(k+1))^6\ell$, and ≤ $(10(k+1))^8\ell$ for $Q_{i,r}$ | **VERIFIED** | `r11_11` | [computed] Shift certificate for $\lg k!+k(2k+1)\lg(k(M+1))\le(10(k+1))^6\ell$; bit-length grid. |
| R11-12 | [L31](../wave-17/astra_w17_41file_deep_reduction_web.md#L31) | Evaluation height ≤ $C(\ell+\lg(n+1))$, $C=(10(k+1))^{12}$ | **VERIFIED** | `r11_12` | [computed] Shift certificates; exponent 7 fails. |
| R11-13 | [L31](../wave-17/astra_w17_41file_deep_reduction_web.md#L31) | An integer root of a nonzero $Q_{i,r}$ is ≤ $(M+1)^{8FC}$ | **VERIFIED** | `r11_13` | [computed] $2M+2\le(M+1)^2$; $4F(10(k+1))^8+1\le8FC$. |
| R11-14 | [L31](../wave-17/astra_w17_41file_deep_reduction_web.md#L31) | $P\ge(4F^3)^{32}>8F(15F)^{12}$, so $(M+1)^{8FC}\le(M+1)^P$ | **VERIFIED** | `r11_14` | [computed] Shift certificate for $F\ge2$; $J!\ge(J/2)^{J/2}$; dropping the factorial fails. |
| R11-15 | [L33–L36](../wave-17/astra_w17_41file_deep_reduction_web.md#L33-L36) | $Q=4^{k+2}(k+1)^4$ bounds each short-normal step | **VERIFIED** | `r11_15` | [computed] $1+\frac32\cdot4^k(k+1)^2\le Q$ and $2k\cdot4^k(k+1)^2\le Q$; $Q=4^k(k+1)^2$ fails. |
| R11-16 | [L36](../wave-17/astra_w17_41file_deep_reduction_web.md#L36) | Both exits give $n\le C_*(\ell+\lg(n+1))$ | **VERIFIED** | `r11_16` | [computed] $A_0/2+A_1$ and $2Q^k(1+C)$ are ≤ $16Q^{k+1}C(F+1)^2$ for $k<30$. |
| R11-17 | [L36](../wave-17/astra_w17_41file_deep_reduction_web.md#L36) | $\lg(n+1)\le2\sqrt n$ gives $n\le16(C_*+1)^2(\ell+1)$ | **VERIFIED** | `r11_17` | [computed] The solved bound $4C^2+2C\ell$ by bisection on a grid. |
| R11-18 | [L36](../wave-17/astra_w17_41file_deep_reduction_web.md#L36) | $\lg\lg S(k,k+1,F,0)<s^3$ | **VERIFIED** | `r11_18` | [computed] Exact bit lengths for $k\le30$ and a shift certificate for all $k,F$. |
| R11-19 | [L36](../wave-17/astra_w17_41file_deep_reduction_web.md#L36) | The other factors of $C_*$ have $\lg<s^4$ | **VERIFIED** | `r11_19` | [computed] Exact bit lengths and a shift certificate. |
| R11-20 | [L36](../wave-17/astra_w17_41file_deep_reduction_web.md#L36) | $16(C_*+1)^2<T_2(s^5)<T_4(s)$ | **VERIFIED** | `r11_20` | [computed] $s^3\ge4s+3$ and $s^5\ge s^3+2$ for $s\ge446$; $s^5\le2^s$ for $s\ge23$. |
| R11-21 | [L36](../wave-17/astra_w17_41file_deep_reduction_web.md#L36) | $\ell+1\le(M+1)^P$, so isolated zeros are ≤ $T_4(s)(M+1)^P$ | **VERIFIED** | `r11_21` | [computed] $4M+4\le2^{(M+1)^2}$. |
| R11-22 | [L38](../wave-17/astra_w17_41file_deep_reduction_web.md#L38) | $R\ge(M+1)^P$, $T\ge T_6(s)(1+R)$, $B=(k+1)P(T+1)+k+P$ | **VERIFIED** | `r11_22` | [read] [SkolemProblem 95–100](../../statements_only/statements_only/SkolemProblem.lean#L95): `(M + 1) ^ P` is a top-level factor of R; the other factors are ≥ 1; `skolemPeriod` = P. |
| R11-23 | [L42](../wave-17/astra_w17_41file_deep_reduction_web.md#L42) | $b=k!+H+490\ge492$ | **VERIFIED** | `r11_23` | [read] [SkolemProblem 166](../../statements_only/statements_only/SkolemProblem.lean#L166). |
| R11-24 | [L44](../wave-17/astra_w17_41file_deep_reduction_web.md#L44) | $\delta=\log(\rho/\rho')\ge2^{-10F(\ell+1)}$ | **VERIFIED** | `r11_24` | [computed] $F(4\ell+1)+2\le10F(\ell+1)$; $\log x\ge(x-1)/2$ on $[1,2]$. |
| R11-25 | [L44](../wave-17/astra_w17_41file_deep_reduction_web.md#L44) | For $n>2^{32b^4}$, $(\sum\lvert c_i\rvert)e^{-n\delta}\le e^{-n\delta/2}$ | **VERIFIED** | `r11_25` | [computed] Shift certificate at $b\ge492$; threshold $2^b$ fails. |
| R11-26 | [L46](../wave-17/astra_w17_41file_deep_reduction_web.md#L46) | $t+1=2^{20b^3}$ gives $Dj\ell/(t+1)\le\delta/2$ and the exponent $j+1/(t+1)$ | **VERIFIED** | `r11_26` | [computed] $20b^3\ge1+3\lg b+10b(b+1)$; $t+1=2^b$ fails. |
| R11-27 | [L46](../wave-17/astra_w17_41file_deep_reduction_web.md#L46) | `singleBound` increases in every argument | **VERIFIED** | `r11_27` | [computed] Exact integers from [EffectiveSubspace 51](../../statements_only/statements_only/EffectiveSubspace.lean#L51) on a grid. |
| R11-28 | [L46](../wave-17/astra_w17_41file_deep_reduction_web.md#L46) | Initial coefficient heights ≤ $2^{b^3}$ | **VERIFIED** | `r11_28` | [computed] Shift certificate. |
| R11-29 | [L46](../wave-17/astra_w17_41file_deep_reduction_web.md#L46) | $\lg S(k,k+1,F,t)\le2^{b^6}$ | **VERIFIED** | `r11_29` | [computed] $b^6\ge(3b+70)(5+b)+7b+6\cdot20b^3+7(b+20b^3+1)$. |
| R11-30 | [L46](../wave-17/astra_w17_41file_deep_reduction_web.md#L46) | Discriminant and support cost $<b^3$; extra cost of $G_FQ^{k+1}(1+2^{b^3})<b^5$ | **VERIFIED** | `r11_30` | [computed] Shift certificates. |
| R11-31 | [L46](../wave-17/astra_w17_41file_deep_reduction_web.md#L46) | Both branches give $n<V$ | **VERIFIED** | `r11_31` | [computed] Polynomial part ≤ $2^{b^6}$; $n<2^{b^6+1}\le2^{b^{10}}$; $V>2^{32b^4}$. |
| R11-32 | [L48–L50](../wave-17/astra_w17_41file_deep_reduction_web.md#L48-L50) | Log place vectors have $\ell^1$ norm $2h_2$; $D'\le4F$ | **VERIFIED** | `r11_32` | [computed] $\prod\max(1,\lvert x\rvert_v)=\prod\max(1,\lvert x\rvert_v^{-1})=H(x)$ for 300 rationals. |
| R11-33 | [L50](../wave-17/astra_w17_41file_deep_reduction_web.md#L50) | $\lvert\mu(E)\rvert\le2D'^2$ | **VERIFIED** | `r11_33` | [computed] $\max\{m:\varphi(m)\le D'\}\le2D'^2$ for $D'<70$. |
| R11-34 | [L50](../wave-17/astra_w17_41file_deep_reduction_web.md#L50) | $P\le T_2(b^3)$ via $J!\le J^J$, $J\le2^{b^2}$ | **VERIFIED** | `r11_34` | [computed] $\lg b\le b/4$ ($b\ge16$); $(b+1)(1+b/4)\le b^2$; $b^2+2b\le b^3$. |
| R11-35 | [L50](../wave-17/astra_w17_41file_deep_reduction_web.md#L50) | $h_2(\lambda_i)\le2P\ell$, $I\le(1+2jH_1G_{D'})^j$, $L\le2ID'^2$, so $j^2L\le T_2(b^5)$ | **VERIFIED** | `r11_35` | [computed] Polynomial part ≤ $b^4\le2^{b^3}$; $\lg(j^2L)\le(b+1)2^{b^3}\le2^{b^3+b}\le2^{b^5}$. |
| R11-36 | [L52](../wave-17/astra_w17_41file_deep_reduction_web.md#L52) | Kernel equations in real coordinates have coefficient $\ell^1$ norm ≤ $2^{j^2L}+1$ | **VERIFIED** | `r11_36` | [computed] $\prod(x_i+iy_i)^{e_i}$ has $\ell^1$ norm $2^{\sum e_i}$; $2^a+2^b\le2^{a+b}+1$. |
| R11-37 | [L52](../wave-17/astra_w17_41file_deep_reduction_web.md#L52) | The coefficients of $f$ have heights ≤ $2P\ell+(10(k+1))^8\ell+2$ | **VERIFIED** | `r11_37` | [computed] Cosmetic slip: Re/Im can double heights ($h(3/5)=2h((3+4i)/5)$). The bound holds through the sharper intermediates (§1.2); only-printed intermediates fail. |
| R11-38 | [L52](../wave-17/astra_w17_41file_deep_reduction_web.md#L52) | $U=T_2(b^6)$ bounds all initial degrees and heights | **VERIFIED** | `r11_38` | [computed] $T_2(b^5)\le T_2(b^6)$; heights ≤ $2^{b^3+1}\le2^{b^6}$. |
| R11-39 | [L52](../wave-17/astra_w17_41file_deep_reduction_web.md#L52) | Each projection replaces $U$ by at most $U^6$ | **VERIFIED** | `r11_39` | [computed] $(2j+2)\lg(U+1)+2\lg(2U+1)\le U$; $2U\cdot3U\le U^6$; $U\mapsto U^2$ fails. |
| R11-40 | [L52](../wave-17/astra_w17_41file_deep_reduction_web.md#L52) | After $2j$ steps ≤ $T_2(b^8)$, as $6^{2j}2^{b^6}\le2^{b^8}$ | **VERIFIED** | `r11_40` | [computed] $b^8\ge b^6+6b$; $T_2(b^6)$ fails. |
| R11-41 | [L52](../wave-17/astra_w17_41file_deep_reduction_web.md#L52) | The negative margin is $a\ge2^{-V}$ | **VERIFIED** | `r11_41` | [computed] Coefficient ratio ≤ $2^{2D'T_2(b^8)}$; $b^8\ge5+b$, $b^{10}\ge b^8+1$. |
| R11-42 | [L52](../wave-17/astra_w17_41file_deep_reduction_web.md#L52) | $\sum\lvert\text{coeff } f\rvert\le2^V$; a chord box of radius $2^{-3V}$ is strictly negative | **VERIFIED** | `r11_42` | [computed] $b^{10}\ge1+2b+8(4+b)$; $2^V2^{-3V}<2^{-V}$. |
| R11-43 | [L54](../wave-17/astra_w17_41file_deep_reduction_web.md#L54) | The kernel $p$ has nonnegative Fourier coefficients of total one and kernel sum ≥ $(2A+1)^{-j}$ | **VERIFIED** | `r11_43` | [computed] $\binom{2A}A(2A+1)\ge4^A$ for $A\le300$; expansion identity at $A=3$. |
| R11-44 | [L54](../wave-17/astra_w17_41file_deep_reduction_web.md#L54) | Outside the box, $p\le\exp(-A2^{-6V}/4)<(2A+1)^{-j}/2$ at $A=2^{10V}$ | **VERIFIED** | `r11_44` | [computed] $(1+\cos(\theta-\varphi))/2=1-\lvert z-w\rvert^2/4$; $1+j(10V+2)\le13V^2\le2^V$. |
| R11-45 | [L54](../wave-17/astra_w17_41file_deep_reduction_web.md#L54) | Liouville gives $\lvert1-\lambda^v\rvert\ge2^{-D'(1+jAH_1)}$; averaging error ≤ $2^{1+D'(1+jAH_1)}/N$ | **VERIFIED** | `r11_45` | [computed] $\lvert\sum_{m<N}z^m\rvert\le2/\lvert1-z\rvert$ on 200 samples. [derived] $h_2(1-\lambda^v)\le1+jAH_1$. |
| R11-46 | [L54](../wave-17/astra_w17_41file_deep_reduction_web.md#L54) | $N=\lceil2^{3+D'(1+jAH_1)}(2A+1)^j\rceil$ forces a visit in every block | **VERIFIED** | `r11_46` | [computed] Error ≤ $(2A+1)^{-j}/4$ and $3/4>1/2$. |
| R11-47 | [L54](../wave-17/astra_w17_41file_deep_reduction_web.md#L54) | $\lg N\le2^{12V}$ | **VERIFIED** | `r11_47` | [computed] $23V^2\le2^V$ for $V\ge14$; $H_1\le2P\ell\le2^V$. |
| R11-48 | [L54](../wave-17/astra_w17_41file_deep_reduction_web.md#L54) | $N<T_4(b^{12})$ and $V+P(N+2)<T_5(b^{16})<T_7(b)$ | **VERIFIED** | `r11_48` | [computed] $b^{12}\ge b^{10}+4$, $b^{16}\ge b^{12}+3$, $b^{16}\le2^b$; iterate 4 fails. |
| R11-49 | [L56](../wave-17/astra_w17_41file_deep_reduction_web.md#L56) | The printed cutoff `(fun x => 2^x)^[7] (k! + H + 490)` gives `PositivityThresholdWith` and `PositivityFiniteWith` | **VERIFIED** | `r11_49` | [read] [SkolemProblem 166](../../statements_only/statements_only/SkolemProblem.lean#L166). [derived] Finitely many classes; sign agreement plus a bounded negative visit. |

## 5. Gate C strength ledger (six anchors)

[derived] The anchors and benchmarks are those of the pinned ledger ([Gate C anchors](../../STRENGTH_LEDGER.md#L16-L21)). No anchor is proved. The `93a61a9` and R11 arrows are archive-internal.

| Universal anchor | Benchmark | Arrows established by W18-6P3 | Arrows established by `93a61a9` and R11 | Audit status |
|---|---|---|---|---|
| **`ANCHOR-ABC`** | `ABC-QUAL-FREY` | ABC appears only as a premise. Relative ⇒ Fields is R1. Fields or Relative gives an explicit real zero-free interval for $L(s,\chi_{-D})$. The Granville–Stark degree-error obstruction is QUALIFIED. Three-term ABC does not replace the four-variable premise | None: `NoIntPairing` uses the integral Lang–Vojta clause, and R11 uses EffectiveSubspace | No arrow to the benchmark; no credit beyond R1 |
| **`ANCHOR-AXD`** | `AXD-DYADIC` | None. Axiom D is undefined in the archive and the prompt, as the response says | None | Untouched |
| **`ANCHOR-ERH`** | `ERH-F12-SIZE` | ERH ⇒ Dirichlet GRH; quartet countermodel to a restricted inference; Mayle–Wang benchmark (QUALIFIED); the EV route has exponent 1/3 | None | VERIFIED as stated; the $F_{12}$ benchmark is untouched |
| **`ANCHOR-ARTIN`** | `ARTIN-A5-PAIR` | ERH + Artin ⇒ GRH for Artin factors; the Hilbert class field count relation | None | No pair holomorphy; no credit |
| **`ANCHOR-DED`** | `DED-A5-RHO4` | Artin ⇒ Dedekind only as the inherited R6 | None | No new credit |
| **`ANCHOR-GEOM`** | `GEOM-INTERFACE` | Literal `InLogLattice` and the signed finLogNorm formula; conditional stabilization (QUALIFIED); Tonelli identity; $E_J$ and Tate obstructions; pure Zilber–Pink optimal finiteness from `ModelHeights`; mixed coefficient and subgroup gaps | `NoIntPairing` from `LangVojtaGenerated` (an archive-internal geometric arrow); none from R11 | Interface identities VERIFIED; no HeightConjecture, Lang–Silverman or Zilber–Pink anchor statement is proved |

**Foundational leverage.** The audited arrows remove FueterPolyaConjecture from both whole-file generating sets (28 exact, 23 free) and certify the Skolem drop 31 → 29. None of them reaches a Gate C benchmark.

## 6. List A — technical uncertainties and edge cases for follow-up spot-checks

1. **External inputs of `93a61a9`.** The proof uses Kawamata's addition formula (noncomplete), Neumann–Norbury Theorem 1.1 with the Cassou-Noguès–Daigle completion (read in the paper), integral Hilbert irreducibility on progressions, Kummer log ramification on toroidal resolutions and Dirichlet's unit theorem. Only Neumann–Norbury was compared with its source here.
2. **Literal clause.** The match of L27 with `LangVojtaGenerated` (BombieriLangConjecture 193–211) is a paper check of a long predicate. No Lean statement of the step exists.
3. **Choice of a general fibre.** The general integer $a$ must avoid finitely many critical values and the exceptional sets of both covers; $m,n$ may depend on the resolved pencil. Both requirements are finite, but the proof does not tabulate them.
4. **Leading forms.** The proof never uses the leading form. Any future re-proof that does would reintroduce the squarefree restriction of 2d1dd84 L87.
5. **Register scope.** K_exact = 28 and K_qual = 23 are Horn-register minima for the stated rule set at the pin, not lower bounds for unrestricted generating sets. Post-pin Astra reports and wiki B433 give K_qual = 22 through a separate arrow that this audit did not examine.
6. **Xiao.** Lemmas 3.2 and 5.3 of v1 fail exactly. FewIfBelow through degree six via Theorem 1.3 remains conditional on a repaired proof.
7. **R11-37.** Re/Im parts can double heights. The printed intermediate is still correct, but only through sharper intermediates that f34eafd does not display.
8. **R11 paper steps.** The cylindrical-projection estimate $U\mapsto U^6$, the "exact exponent $j+1/(t+1)$" step and Liouville's inequality are re-derived symbolically, not formalized.
9. **Non-simple classes.** The computable sign threshold for non-simple classes (`SignThresholdEffective`) is described qualitatively in f34eafd. Its existence is all that the clause needs, and it was not re-derived numerically.
10. **P3-37.** The literal `kappa41` argument is 1295, not 215. It is harmless because the lower bound ignores $u$.
11. **P3-21.** Pazuki's −2.08 is imported. Only the qualitative divergence was checked.
12. **P3-47.** λ ∈ $k_{(2)}$ was verified for the nine class-number-one fields. For general $D$ it rests on level-2 Shimura reciprocity. The interval's budget has slack: any $\delta_F\le L_D$ suffices.
13. **P3-23 and P3-27.** The irrational-sector theorem is imported. 6P3's citation names Sury–Vsemirnov but links a Nathanson paper. The real-coefficient scope is argued by 2d1dd84, not by 6P3. Post-pin, wiki B426 derives both sector clauses from Vojta. If that holds, ⇐ needs no import under Vojta; it was not audited here.
14. **P3-26.** The quadratic Fueter–Pólya classification is imported.
15. **P3-28.** Bresciani's exact hypotheses were not compared with the archive's `BombieriLang`, which is at least as strong (every number field).
16. **P3-42.** Bernays and the injection into principal norm-form values after clearing denominators are sketched.
17. **P3-54.** The divergence shown concerns 6P3's own upper envelope. The literal envelope needs Siegel's ineffective bound (2d1dd84 L48). This obstructs the substitution only.
18. **P3-59.** Mayle–Wang's constants and Larson–Vaintrob's alternative are imported.
19. **P3-18.** The Wave-17 α dictionary is not in the archive or the response.
20. **P3-15 and P3-16.** The `logHeight₁` normalization does not matter: the witness $G+q+8$ holds for both the $k^2$ and $k^3$ counts.
21. **P3-13.** The CM points on $X_{\rm ns}^+(p)$ refute a proof strategy, not Serre uniformity.
22. **P3-62.** 6P3's 29/26 accounting predates `93a61a9`. At the pin the minima are 28/23.
23. **Archive.** The 108 line guards pin every literal used. The archive's placeholder theorems supply no proofs.
24. **Verifier scope.** Universal inequalities are proved by shift certificates or base-plus-ratio. Analytic identities (Kronecker limit formula, $L'$, $\lvert j\rvert$) are checked numerically at sample discriminants. No Lean is run.

## 7. List B — high-impact load-bearing audited claims

1. **`93a61a9`: integral Lang–Vojta ⇒ `NoIntPairing`** over every Newton polygon — VERIFIED as a deduction from cited theorems (NIP-01 to NIP-15).
2. **FueterPolyaConjecture leaves both generating sets**: K_exact 29 → 28 and K_qual 24 → 23, recomputed (NIP-16).
3. **R11: EffectiveSubspace ⇒ SkolemProblem** at the printed cutoffs — all 49 budgets VERIFIED. With R12, the literal census 31 → 29 is certified.
4. **Relative ⇒ Fields** at the printed constants (P3-45, register R1) — VERIFIED.
5. **An explicit real zero-free interval** $1-1/(1200CL_D^{E+2})<s<1$ from literal ABC (P3-46 to P3-53) — VERIFIED.
6. **Serre**: coverage for $d\ge3$ and $d=1$, the quadratic residual interval and the rational-$j$ elimination (P3-10 to P3-12) — VERIFIED.
7. **Torsion**: $\mathbb Q^{\rm tr}(i)$, the Lang–Silverman bound and the printed-constant mismatch (P3-05 to P3-08) — VERIFIED.
8. **CountSharp quadratic vacuity** (P3-14) and **Shafarevich height ⇒ count** with $G+q+8$ (P3-15) — VERIFIED.
9. **PolynomialValues ⇔ FewIfBelow ∧ DegreeTwo** — QUALIFIED. The ⇐ direction imports a theorem (P3-23).
10. **Bombieri–Lang and Vojta ⇒ NoRatPairing** — QUALIFIED on Bresciani. The Vojta specialization itself is VERIFIED (P3-28, P3-29).
11. **`termsConst` > $T_6(421)$ and the printed `RatInjective`** — VERIFIED, with the cosmetic 1295 (P3-36 to P3-38).
12. **Unconditional `NoIntPairing` exclusions** for degree ≤ 2 and homogeneous polynomials — VERIFIED (P3-32, P3-33).
13. **The Xiao v1 counterexamples** — exact (NIP-17).
14. **The Granville–Stark obstruction** — QUALIFIED; it needs Siegel's lower bound (P3-54).
15. **The $E_J$, Tate and $E_q$ obstructions to global or uniform transfer** — VERIFIED, except Pazuki's constant (P3-20 to P3-22, P3-60).

## 8. Verifier stages

[computed] Stage budgets are SIGALRM limits. The timings come from the run that generated this report.

| Stage | Budget (s) | Measured (s) | Checks | Code |
|---|---:|---:|---|---|
| `custody` | 60 | 0.15 | SHA-256 and sizes of 6 inputs; pinned blobs; untracked-at-pin files; pinned ledger rows 16–21; three Astra ancestors; unchanged inputs at HEAD; drift | [L409–L437](../checks/opus_audit_w18_6p3_fueter_and_r11_check.py#L409-L437) |
| `archive` | 30 | 0.02 | 41 members read in memory; 7,424 lines; 108 line guards; no `BoundedPencilSections`, no Axiom D | [L440–L465](../checks/opus_audit_w18_6p3_fueter_and_r11_check.py#L440-L465) |
| `abc` | 120 | 0.97 | Relative ⇒ Fields; constants; Legendre map; ray class degrees and discriminants; h(j) budget; $\lvert j_D\rvert$; class numbers; $L'$; small $D$; Kronecker limit formula; obstruction; zero sums | [L469–L655](../checks/opus_audit_w18_6p3_fueter_and_r11_check.py#L469-L655) |
| `bridge` | 120 | 0.17 | Serre thresholds; $\mathrm{GL}_2/\mathrm{SL}_2$ brute force; CM curve; $E_J$, Legendre, Tate; Ackermann; Shafarevich counts; $N_2$; class-field count; EV; $y^2=x^3-2$ | [L659–L848](../checks/opus_audit_w18_6p3_fueter_and_r11_check.py#L659-L848) |
| `polyvalues` | 60 | 0.03 | Degree-two collisions; Schur–Hensel; Pell and shear; norm form; `termsConst` trace; Xiao; coprime covers | [L852–L952](../checks/opus_audit_w18_6p3_fueter_and_r11_check.py#L852-L952) |
| `nointpairing` | 60 | 0.01 | Two-place collision; real quadratic units; inert parity; Horn register 29 → 28, 24 → 23; f34eafd census | [L956–L1069](../checks/opus_audit_w18_6p3_fueter_and_r11_check.py#L956-L1069) |
| `r11` | 120 | 0.23 | R11-01 to R11-49 | [L1080–L1546](../checks/opus_audit_w18_6p3_fueter_and_r11_check.py#L1080-L1546) |
| `ledger` | 30 | 0.00 | 63 + 17 + 49 rows; tally; the QUALIFIED set; Gate C rows; lists; the quoted SHA-256 and selftest count | [L1550–L1582](../checks/opus_audit_w18_6p3_fueter_and_r11_check.py#L1550-L1582) |
| `deliverables` | 30 | 0.01 | Privacy scan of verifier, report and entry; the entry cites both files | [L1585–L1599](../checks/opus_audit_w18_6p3_fueter_and_r11_check.py#L1585-L1599) |

## 9. Reproduction

[read] From the repository root:

```
uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w18_6p3_fueter_and_r11_check.py
uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w18_6p3_fueter_and_r11_check.py --selftest
uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w18_6p3_fueter_and_r11_check.py --final --json
```

The verifier writes nothing. `--final` requires all three deliverables, and `--stage NAME` runs selected stages. The whole run takes about 1.60 s, so it keeps no checkpoint. The stage table is [`STAGES`](../checks/opus_audit_w18_6p3_fueter_and_r11_check.py#L1602-L1616), and the mutation controls are in [`mutations()`](../checks/opus_audit_w18_6p3_fueter_and_r11_check.py#L1633-L1700).
