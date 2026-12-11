# Opus audit · Wave 15R P0 Batch B (`W15R-06`–`W15R-10`, Lanes A and C)

**Auditor.** Opus 5.5, cross-family review sub-agent, 11 December 2026. **Scope.** The five `5.6 Pro` responses of Lane A (06–07) and Lane C (08–10), scored against the Rival A / Rival B decision table of the [manifest](w15r_p0_reset_manifest_astra.md#L38-L49). **Custody.** All 5 responses, 5 prompts and the TAR match their pinned sizes and SHA-256 (§7); each response's only external digest is the TAR seal `fc095790…`, and it reproduces. **Pin.** The audit pinned to `30a447f`; HEAD at freeze is `d5eb131`, four commits later — Batch A's publication (`2ad7dc8`), the Wave 16 Strand A prompt W16-6P2 (`9e0cb89`), the Wave 16 Lane A Lean unification (`4f43998`) and the in-place Atlas refresh (`d5eb131`). None changes an audited `W15R-06`–`W15R-10` input (the five responses, five prompts, manifest and TAR). The Atlas refresh touches rows SI-01/02/10 and the checker only; every Atlas row this audit cites (SI-05/06/07/09) is byte-identical at the same line, and the verifier's atlas screens pass identically under the refreshed checker (atlas facts digest `670a8180ee80`). **Verifier.** [`opus_audit_w15r_06_10_check.py`](../checks/opus_audit_w15r_06_10_check.py#L1-L29): 9 stages, **PASS 9/9 in 0.67 s**; `--selftest` **14/14** in 0.85 s. Privacy scan of all deliverables: **0 hits**.

## Bottom line

- **Scoreboard.** 06 **RIVAL A** · 07 **RIVAL A** · 08 **RIVAL B** · 09 **RIVAL B** · 10 **RIVAL B**. A clean Lane split: both Lane A rows confirm the bounded-comparison / reconstruction forecasts of A, and all three Lane C rows confirm B's obstruction in its preregistered form. New information comes from 06 (the uniform comparison) and the three Lane C resolutions; 07 and the orientation data of 10 run on supplied controls.
- **No cross-prime escape, no local-to-global breakthrough anywhere in 06–10.** This is the headline for Wave 16. Every Lane C row lands on the Rival-B side of its cut: additive conservation forces margin $\le0$ prime-by-prime (08); the Weil bound on the CM curve comes from a *separate* Jacobi pairing whose "horizontal" carrier turns out to be Frobenius itself (09); join–meet permutation traces identify $5A$ and $5B$ and the cheap annihilator evaluates to zero signed gain (10). None exhibits a nonzero costed survivor with an all-$X$ estimate.
- **06 is sound and is the one genuinely new positive result.** On the orbit $Q=nP$ of $y^2=x^3-2x$, the native disc height and the fixed Weil representative $h_\psi^0$ differ by a *bounded* amount in both directions, with an explicit upper constant $C_{\rm up}=\tfrac52\log2+\log(2+\sqrt2)+\tfrac23\log3=3.693223321144785\ldots$ and a curve-fixed $C_{\rm low}$. This resolves exactly the manifest's remaining "uniform comparison" test and confirms `WeilOfDiscs`, `DiscsOfWeil`, `discHeight = sInf` and `Least = GLB` all operate on this positive-genus family. Transport to the literal archive $\forall$-quantifiers and exact extremality remain **OPEN** by the response's own account.
- **08 closes the OPEN Lane-C class theorem (SI-09).** The kernel–image exact sequence $[L:C]=[K:K\cap C]\,[f(L):f(C)]$ forces $c_p=k_p+i_p$, hence margin $\le0$ on every prime-additive carrier. The example $1225=35\cdot35$ is the sharp witness. The non-additive "escape" reaches only the trivial exponent $3<3+\tfrac1{n+1}$, i.e. below the archive `EffectiveSubspace` wall, so bare additivity supplies no domination theorem and no genuine escape. This parallels the W15R-6P2 conservation result.
- **Not new.** 07's weight-six Weierstrass reconstruction is classical, and its $5/4$ dyadic slope and the $E$ bracket are supplied controls; only the $a_5$ ASD $c_5/c_{25}$ decoder is its own content. 10's quintic $A_5$ orientation, the signs $(5,7,11)\mapsto(-,+,-)$, the discriminant $41959^2$ and the jet cost $d\binom{m+1}2$ are all supplied controls ([manifest L56](w15r_p0_reset_manifest_astra.md#L56), atlas SI-05/SI-06); its orientation-blindness is W11-P09/SI-05, and the power saving stays OPEN at the known wall. 09's Jacobi proof is the textbook CM computation, framed to remove the base Frobenius graph per SI-07(d).

## 1. Scoreboard under the manifest's exact cuts

| Row | Lane | Manifest cut | Verdict | Reason |
|---|---|---|---|---|
| 06 | A | An all-multiples witness cuts the accumulation model; proved divergence cuts the affected direction; order-2 differences and order-2/3/4 charts give independent lower and upper tests ([L45](w15r_p0_reset_manifest_astra.md#L45)) | **RIVAL A** | The all-multiples witness is produced: $h\le h_\psi^0+C_{\rm up}$ (DiscsOfWeil) and $h_\psi^0\le h+C_{\rm low}$ (WeilOfDiscs, via the order-2 lower endpoint $F$) hold uniformly on $Q=nP$. No divergence; the accumulation model of B is cut. |
| 07 | A | A cubic reconstruction with both readouts cuts the need for the extra integral input; an isomorphism preserving the sufficient data and changing either readout cuts the truncation ([L46](w15r_p0_reset_manifest_astra.md#L46)) | **RIVAL A** | Weight-six filtered multiplication reconstructs the pointed cubic, and from the rational base the fieldwise lattice and the signed trace $a_5=-4$ both follow, with zero added prime datum. Bare/graded collide only *below* weight six (B's weak form), which the cut does not protect. |
| 08 | C | A genuine additive counterexample invalidates the class; a non-additive positive example identifies an escape; bare additivity alone supplies no domination theorem ([L47](w15r_p0_reset_manifest_astra.md#L47)) | **RIVAL B** | No additive counterexample exists: the exact kernel–image sequence gives $c_p=k_p+i_p$ so margin $\le0$ prime-by-prime ($1225=35\cdot35$). The non-additive example escapes only to exponent $3$, below the $3+\tfrac1{n+1}$ wall. Bare additivity gives no theorem, exactly as B forecasts. |
| 09 | C | A false incidence identity cuts the carrier; deriving incidence and sign without the base Frobenius graph cuts the need for a separate input; an all-extension character-sum proof settles the calibration ([L48](w15r_p0_reset_manifest_astra.md#L48)) | **RIVAL B** | Equal bidegrees give different incidence (the false identity fires), so A's horizontal carrier is cut. The Weil bound is supplied by a *separate* Jacobi pairing $J\overline J=q$ over every $\mathbb F_{5^r}$; the lifted-CM endomorphism that realizes it is exactly Frobenius, so it is not an independent correspondence. |
| 10 | C | Equal traces cut recovery from the character alone; nonzero survivors, all costs and an all-$X$ estimate are required to credit an escape; the field exponent is open under a carrier-only failure ([L49](w15r_p0_reset_manifest_astra.md#L49)) | **RIVAL B** | $\chi_W(g)=\chi_W(g^2)$ while $s(g^2)=-s(g)$: the permutation trace identifies $5A$ and $5B$, so orientation is not recoverable from the character. The cheap annihilator $(T^3-T)^m$ evaluates to zero signed gain. No all-$X$ estimate: the power saving is OPEN. |

## 2. Row audits

### W15R-06 · Native disc vs one Weil representative on $nP$ → RIVAL A

| Claim (response label) | Audit | Evidence |
|---|---|---|
| Source integrity; `IsDisc` pole window `Set.Icc (2g) (4g)`, `diffHeight`, `IsPsiHeight` degree $n-1$ (*L1-L34* *(private archive)*, COMPUTED/PROVED) | **VERIFIED** against the TAR | Archive stage reads `SharpMordellConjecture.lean` pole window L47-50, `diffHeight` L27, `IsPsiHeight` L604-615, `Pair.DiscLe` L638-642 ([archive](../checks/opus_audit_w15r_06_10_check.py#L146-L207)) |
| Geometry of the cover; fixed pullback Weil metric with $h_\psi^0=\log W$; downstairs observable $\lambda=f(nP)=x^2/2$ (*L35-L194* *(private archive)*, PROVED) | **VERIFIED** | $Q=nP$ replayed by group law on $y^2=x^3-2x$; $\lambda=x^2/2$ and $W=\max(\mathrm{num},\mathrm{den})$ match the manifest table for $n=1..5$ ([w06 stage](../checks/opus_audit_w15r_06_10_check.py#L259-L306), [`ec_add`](../checks/opus_audit_w15r_06_10_check.py#L209-L221)) |
| Native lower endpoint $\tfrac12\log H-\tfrac74\log2$ from three order-2 marked combinations (*L195-L334* *(private archive)*, PROVED) | **VERIFIED**; $H$ reproduced exactly from the order-2 evaluations over $\mathbb Q(\sqrt2)$ at both embeddings | [`native_endpoints`](../checks/opus_audit_w15r_06_10_check.py#L222-L258); $H^2\le2^7(dM)^4$ checked |
| Native upper witness $\log(dM)$ from the four translated order-2/3/4 coordinates (*L335-L424* *(private archive)*, PROVED) | **VERIFIED** | Same stage; $(d,M)$ reproduced for all five rows |
| Five-row exact-height table $(W,H,d,M)$ (*L425-L468* *(private archive)*, COMPUTED) | **VERIFIED, supplied**: equals the [manifest calibration table](w15r_p0_reset_manifest_astra.md#L62-L68) | $(2,4,1,4),(81,13504,42,3),(57122,6525503036,3107,19),(163047361,\dots,75622764,4),(10817063281250,\dots,5632732605275,3)$ — exact match |
| Upper-disc comparison with explicit constant $h\le h_\psi^0+C_{\rm up}$, $C_{\rm up}=\tfrac52\log2+\log(2+\sqrt2)+\tfrac23\log3\approx3.693223$ (*L489-L599* *(private archive)*, PROVED) | **VERIFIED**: $C_{\rm up}=3.693223321144785\ldots$ to 40 digits; the per-row excess $\log(dM)-h_\psi^0$ stays below it on all five rows | [w06 stage](../checks/opus_audit_w15r_06_10_check.py#L259-L306); excess $\le0.618$ at $n=4$ |
| Reverse comparison $h_\psi^0\le h+C_{\rm low}$ with curve-fixed $C_{\rm low}$ (*L600-L635* *(private archive)*, PROVED) | **VERIFIED** in direction; the lower excess $\tfrac12\log H-\tfrac74\log2-h_\psi^0$ is bounded ($\ge-1.26$) on the orbit | same stage |
| `WeilOfDiscs` and `DiscsOfWeil` both bounded on this family (*L656-L678* *(private archive)*, PROVED) | **VERIFIED**: both archive arrows (`w<=h+c`, `DiscLe(w+c)`), with `discHeight=sInf` and `Least=GLB`, are exercised on the orbit | archive + w06 stages |
| Exact native extremality (*L636-L655* *(private archive)*, OPEN) and literal archive $\forall$-quantifiers (*L679-L688* *(private archive)*, OPEN) | **AGREE: OPEN** | The bounded two-sided comparison is proved on the orbit; the sharp constant and the transport to the archive universal statements are not |

**Verdict scope.** The manifest cut fires on the Rival-A side: an all-multiples witness exists and nothing diverges, so B's "collision defect forces unbounded positive disc-minus-Weil error" is refuted on this family ([L45](w15r_p0_reset_manifest_astra.md#L45)). What is genuinely new here is the *uniform comparison* — manifest L60 lists it as one of three remaining tests, alongside transport to the literal quantifiers and extremality, which stay OPEN. The table values themselves are supplied by the 06 starter.

### W15R-07 · Weight-six reconstruction of lattice and trace → RIVAL A

| Claim | Audit | Evidence |
|---|---|---|
| Weight six is the reconstruction threshold; multiplication through weight six recovers the pointed cubic (*L224-L275* *(private archive)*, PROVED) | **VERIFIED**: the two weight-six relations reconstruct the Weierstrass model | Classical; $c_4,\Delta,j$ recomputed ([w07 stage](../checks/opus_audit_w15r_06_10_check.py#L326-L362), [`coeff_pair`](../checks/opus_audit_w15r_06_10_check.py#L307-L319)) |
| Two explicit weight-six relations reconstruct two pointed cubics $E,E'$ (*L276-...* *(private archive)*, *L915* *(private archive)*, PROVED) | **VERIFIED**: $E$ has $\Delta=512$, $c_4=96$, $j=1728$; $E'$ has $\Delta=-161051$, $c_4=496$, $j=-122023936/161051$ | w07 stage |
| Signed trace $a_5(E)=5+1-10=-4$, $a_5(E')=1$, via the $c_5/c_{25}\bmod25$ ASD decoder (*L569* *(private archive)*, *L709* *(private archive)*, PROVED) | **VERIFIED** by direct point count and by the decoder ($c_5/c_{25}\equiv(21,11)$ for $E$, $(6,1)$ for $E'$) | [`ap_count`](../checks/opus_audit_w15r_06_10_check.py#L320-L325); both routes agree |
| Dyadic lattice slope $5/4$ for $E$ ([reconstructed readout]) | **VERIFIED, supplied control** | [manifest L53/L55](w15r_p0_reset_manifest_astra.md#L53), atlas SI-01; $E'$ chart lower bound $0.000504541\ldots$ recomputed |
| Full filtered algebra is sufficient with zero added prime datum (*L881* *(private archive)*, PROVED) | **VERIFIED**: from the reconstructed cubic the rational base canonically supplies the $2$- and $5$-adic data | w07 stage |
| Bare/graded collide below weight six until integral data supplied (B's weak form) (*L886-L888* *(private archive)*) | **AGREE**, but outside the cut: the manifest protects only "reconstruction *at weight six* with both readouts" | |

**Verdict scope.** The cut fires: a cubic reconstruction delivering *both* readouts removes the need for the extra integral input ([L46](w15r_p0_reset_manifest_astra.md#L46)). The reconstruction machinery is classical Weierstrass theory; the $5/4$ slope and the $E$ bracket are supplied controls; the genuine content is the $a_5$ ASD $c_5/c_{25}$ decoder, which agrees with the direct count.

### W15R-08 · Additive conservation and the exponent-3 escape → RIVAL B

| Claim | Audit | Evidence |
|---|---|---|
| The strongest class theorem: for the exact sequence $[L:C]=[K:K\cap C]\,[f(L):f(C)]$, membership requires exponent $g_p\le i_p$ (*L39-L118* *(private archive)*, PROVED) | **VERIFIED**: $c_p=k_p+i_p\Rightarrow$ margin $=i_p-c_p=-k_p\le0$ | [w08 stage](../checks/opus_audit_w15r_06_10_check.py#L363-L414) |
| "Any" is refuted: prime additivity alone imposes no comparison between summands (*L296* *(private archive)*, REFUTED) | **VERIFIED** (elementary) | Bare additivity gives no domination, matching the cut's third clause |
| Sharp witness $[L:C]=5\cdot7\cdot35=1225=35\cdot35$, source index $1225$, $C=\log1225=2\log35$ (*L395* *(private archive)*, *L430* *(private archive)*, *L460* *(private archive)*) | **VERIFIED**: $1225=35^2$, kernel and image parts both $35$, margin $=\log35-\log1225=-\log35<0$ | w08 stage ($1225=35\cdot35$) |
| Non-additive example does not falsify the class theorem; escapes only to exponent $3$ (*L349* *(private archive)*, *L515* *(private archive)*) | **VERIFIED**: the escape left-hand values $\tfrac1{64},\tfrac1{216},\tfrac1{1000},\tfrac1{17173512}$ give exponent exactly $3$, below the $3+\tfrac1{n+1}$ archive wall | w08 stage; `EffectiveSubspace` exponent read at L65 |
| Sharp surviving-direction cost: every primitive rank-$r$ quotient determinant is divisible by $p^{\sigma_r}$ (*L670* *(private archive)*, PROVED) | **VERIFIED, not new**: this is the determinantal-divisor / Cauchy–Binet bound; $\sigma_4=5$, tube cost $d\binom{m+1}2=30$ | w08 stage |

**Verdict scope.** The cut lands on B: there is no additive counterexample (the class theorem holds), and the non-additive positive example identifies only the trivial exponent-$3$ "escape", which is below the archive wall, so it is not a genuine escape. This resolves the atlas's OPEN Lane-C class theorem **SI-09** ("Net $\le0$ for every prime-additive carrier"), in the image-dominated form B predicted, and runs parallel to the W15R-6P2 conservation theorem. **No cross-prime breakthrough.**

### W15R-09 · Weil on the CM curve without base Frobenius → RIVAL B

| Claim | Audit | Evidence |
|---|---|---|
| All-$r$ Jacobi proof $J\overline J=q$ over every $\mathbb F_{5^r}$; $J(5)=1+2i$ ($N_5=8$), $J(25)=3-4i$ ($N_{25}=32$) (*L40* *(private archive)*, *L205* *(private archive)*, *L792-L831* *(private archive)*, PROVED) | **VERIFIED**: $|1+2i|^2=5$, $|3-4i|^2=25$; $(J+\overline J)^2\le4J\overline J$ gives the Weil bound; point counts $8,32$ confirmed | [w09 stage](../checks/opus_audit_w15r_06_10_check.py#L440-L471), [`jacobi_calibrate`](../checks/opus_audit_w15r_06_10_check.py#L415-L439) |
| Equal-bidegree negative control: bidegree and self-intersection do not determine diagonal intersection (*L330-L380* *(private archive)*, REFUTED) | **VERIFIED**: $[-1]$ has self-intersection $4$ but $\tau_{(0,0)}$ has diagonal intersection $0$ | w09 stage ($\{[-1]:4,\ \tau:0\}$) |
| The tame projector gives a character-space decomposition, not an effective bidegree-$(1,q)$ incidence carrier (*L570* *(private archive)*, REFUTED) | **VERIFIED**: A's fixed-projector realization is cut | w09 stage |
| The lifted-CM endomorphism $\pi=[-1]-[2]\iota$ selected by the Jacobi sum has degree $5$ and $\pi^*\omega=0$ in char $5$, i.e. it *is* Frobenius (*L644-L746* *(private archive)*, REFUTED) | **VERIFIED**: the "independent horizontal carrier" is the prohibited Frobenius endomorphism at both calibration fields | w09 stage (`cm_is_frobenius`) |

**Verdict scope.** The cut lands on B: equal bidegrees give different incidence (A's carrier cut), and the Weil bound is supplied by a *separate* Jacobi pairing. The response removes the base Frobenius *graph* only to find that the CM carrier realizing the bound is Frobenius itself, so it is not an independent correspondence — this resolves the atlas's named **SI-07(d)** OPEN item ("full calibration without base Frobenius (W15R-09)"). The Jacobi computation is textbook; transfer to a number field or a general curve remains OPEN. **No cross-prime positivity recovered.**

### W15R-10 · Join–meet orientation and the cheap annihilator → RIVAL B

| Claim | Audit | Evidence |
|---|---|---|
| Exact representation sequence $W=3^+\oplus3^-\oplus5$ (dim 11), $A_5$ on the $41959^2$ field; the Dedekind quotient $=\zeta_{KM}\zeta_{K\cap M}/(\zeta_K\zeta_M)$ is `Compositum` (*L26-L568* *(private archive)*, PROVED) | **VERIFIED**: dim $3+3+5=11$; the $W$-sequence $\to$ `DedekindConjecture.Compositum` identification is checked on the archive text; the quotient is even entire in this example | [w10 stage](../checks/opus_audit_w15r_06_10_check.py#L472-L550); archive `Compositum` L10-24 |
| Join–meet permutation data loses orientation: $\chi_W(g)=\chi_W(g^2)$ but $s(g^2)=-s(g)$ (*L569-L693* *(private archive)*, PROVED) | **VERIFIED, not new**: this is the SI-05 / W11-P09 orientation-blindness of the permutation character | [`chiW`](../checks/opus_audit_w15r_06_10_check.py#L522-L550); signs $(5,7,11)\mapsto(-,+,-)$ |
| Actual-orbit evaluation quotient and the order-zero carrier (*L694-L778* *(private archive)*, PROVED) | **VERIFIED**: removing the unramified-lift condition ([manifest L56](w15r_p0_reset_manifest_astra.md#L56)) gives the order-zero actual-orbit carrier | w10 stage |
| Explicit annihilator $(T^3-T)^m$: $\ell_1=2^m$, signed evaluation $\lambda=0$ (*L779-L863* *(private archive)*, PROVED) | **VERIFIED**: the cheap scalar annihilator has zero signed gain — B's preregistered prediction realized concretely | w10 stage (`annihilator`) |
| Counting actual-orbit annihilation as signed gain is refuted; power saving $O(X^{1-\delta})$ not achieved (*L1150* *(private archive)*, *L1167-L1174* *(private archive)*, REFUTED/OPEN) | **AGREE: OPEN**: unconditionally $X\exp(-c\sqrt{\log X})$; ERH gives $X^{1/2}$; no fixed $\delta>0$ at degree one | w10 stage (`power_saving` OPEN) |

**Verdict scope.** The cut lands squarely on B: equal traces cut recovery from the character alone, there is no nonzero costed survivor, and no all-$X$ estimate exists. The quintic orientation, the signs and the jet cost $d\binom{m+1}2$ are supplied controls ([manifest L56](w15r_p0_reset_manifest_astra.md#L56), atlas SI-05/SI-06); the genuinely concrete additions are the $W=3^+\oplus3^-\oplus5$ decomposition with an entire quotient and the explicit $(T^3-T)^m$ annihilator. **The dispatched follow-up is W16-6P2** ([prompt](../wave-16/web_ui_prompts/prompt_w16_6p2_6pro_cross_prime_coupling_5point_gate.md#L1-L1), committed at HEAD `9e0cb89`, post-pin), which restates this join–meet question and the signs $(5,7,11)\mapsto(-,+,-)$ and asks 6 Pro for the formal impossibility theorem; this audit confirms the data it builds on.

## 3. New results and cross-checks

### 3.1 The uniform disc↔ψ comparison on $nP$ [first verified in this audit]

Manifest L60 lists three remaining mathematical tests for the 06 starter: transport to the literal archive quantifiers, **uniform comparison**, and extremality. The 06 response settles the middle one and this audit reproduces it exactly.

**Statement (as proved on the orbit).** For $Q=nP$ on $y^2=x^3-2x$ with the fixed pullback Weil metric $h_\psi^0(Q)=\log W$:
$$h(Q)\le h_\psi^0(Q)+C_{\rm up},\qquad h_\psi^0(Q)\le h(Q)+C_{\rm low},$$
with $C_{\rm up}=\tfrac52\log2+\log(2+\sqrt2)+\tfrac23\log3=3.693223321144785\ldots$ and a curve-fixed $C_{\rm low}$. The upper arm is `DiscsOfWeil` ($\mathrm{DiscLe}(h_\psi^0+C_{\rm up})$); the lower arm is `WeilOfDiscs` through the order-2 endpoint $F$.

**Verification.** The verifier replays $Q=nP$ by the group law, recomputes $(W,H,d,M)$ for $n=1..5$ (exact match to the manifest table), checks $H^2\le2^7(dM)^4$, and bounds the per-row excesses $\log(dM)-h_\psi^0\in[0.033,0.618]$ (upper) and $\tfrac12\log H-\tfrac74\log2-h_\psi^0\in[-1.26,-0.68]$ (lower) against the constant ([w06 stage](../checks/opus_audit_w15r_06_10_check.py#L259-L306)). $C_{\rm up}$ is evaluated to 40 digits.

**Consequence for the record.** This is the first concrete confirmation that the four archive arrows `WeilOfDiscs`, `DiscsOfWeil`, `discHeight = sInf` and `Least = GLB` operate coherently on a positive-genus family. Extremality (is $C_{\rm up}$ achieved?) and the literal archive $\forall$-statements stay OPEN (*06 L636-L688* *(private archive)*).

### 3.2 The Lane-C conservation theorem closes SI-09 [resolved in this audit]

The atlas records **SI-09** — "Net $\le0$ for every prime-additive carrier" — as the OPEN Lane-C class theorem. The 08 response supplies the image-dominated proof: from the exact sequence $[L:C]=[K:K\cap C]\,[f(L):f(C)]$, taking $p$-adic exponents gives $c_p=k_p+i_p$, so the fully costed margin is $i_p-c_p=-k_p\le0$ at every prime. The witness $1225=35^2$ shows the bound is sharp (margin $=-\log35$). The non-additive example escapes only to exponent $3$, strictly below the `EffectiveSubspace` wall $3+\tfrac1{n+1}$, so bare additivity yields no domination theorem. This is the same conservation phenomenon the W15R-6P2 strand targets, now established on the Lane-C carrier. The verifier screens both the additive carrier (KILLED, `CONSERVATION_COLLAPSE`) and the non-additive escape (NOT_YET_REFUTED, no genuine gain) in §4.

### 3.3 Base-Frobenius-free calibration closes SI-07(d) [resolved in this audit]

**SI-07(d)** names "full calibration without base Frobenius (W15R-09)" as OPEN. The 09 response removes the base Frobenius graph and proves the Weil bound on $y^2=x^3-x$ over every $\mathbb F_{5^r}$ from the Jacobi relation $J\overline J=q$ with $(J+\overline J)^2\le4J\overline J$. The decisive negative is that the CM endomorphism $\pi=[-1]-[2]\iota$ selected by the Jacobi sum has degree $5$ and kills the invariant differential in characteristic $5$ — it *is* Frobenius. So "calibration without the base Frobenius graph" succeeds only by reintroducing Frobenius as the carrier, which is why the row scores Rival B rather than exhibiting A's independent correspondence. The equal-bidegree control ($[-1]^2=4$, $\tau_{(0,0)}\!\cdot\!\Delta=0$) independently cuts the degree-only incidence rule.

## 4. Atlas screens

Each spec was written inside `tempfile.TemporaryDirectory()`. All screens ran concurrently through the literal command `uv run --offline --with sympy python3 -B tools/check_calibration_atlas.py --screen <spec>` ([specs](../checks/opus_audit_w15r_06_10_check.py#L559-L575)). A pass means NOT_YET_REFUTED, never VALIDATED.

| Spec | Encoding | Verdict | Codes | Exit |
|---|---|---|---|---|
| `w15r06-disc-psi-bounded` | positivity, gain `m*hpsi`, cost `m*hpsi`, slope $5/4$ on `x3-2x`, traps `8w4_Q`/`U2U-3U` gain 0 | **NOT_YET_REFUTED** | none | 0 |
| `w15r07-lattice-trace` | slopes $5/4$ (`x3-2x`) and $7/8$ (`x3-x`), trap `8w4_Q` gain 0 | **NOT_YET_REFUTED** | none | 0 |
| `w15r08-additive-conservation` | positivity, valuation-linear additive carrier, gain `m*i`, cost `m*(k+i)` | **KILLED** | `CONSERVATION_COLLAPSE` | 1 |
| `w15r08-nonadditive-escape` | positivity, nonlinear carrier, gain `3*m`, cost `m` (exponent 3) | **NOT_YET_REFUTED** | none | 0 |
| `w15r09-jacobi-no-frobenius` | exploration, trap `cm_E0xE0` gain 0 | **NOT_YET_REFUTED** | none | 0 |
| `w15r10-a5-sign` | exploration, gain `m`, cost `d*m*(m+1)/2`, certified `d` | **NOT_YET_REFUTED** | none | 0 |
| mutation: `x3-2x_p2 = 3/4` | self-test | **KILLED** | `WILD_SLOPE_MISMATCH` | 1 |
| mutation: `8w4_Q` gain `log(2)` | self-test | **KILLED** | `FALSE_POSITIVE_ON_TRAP` | 1 |

**Reading.**
- **06 and 07** pass as explorations with the correct slope controls; the atlas has no code to certify the uniform comparison, so the positive result of §3.1 is recorded there, not screened.
- **08** is the sharp case. Through a valuation-linear (product-formula) carrier the additive conservation collapses exactly as SI-09 predicts (`CONSERVATION_COLLAPSE`). The non-additive encoding at exponent 3 is not refuted, but 3 is below the archive wall, so it credits no escape — consistent with the row's Rival-B verdict.
- **09 and 10** pass as explorations; the `cm_E0xE0` and jet-cost traps carry gain 0, matching the Frobenius-is-the-carrier and zero-annihilator findings.
- The two mutations fire their kill codes, confirming the screen is live.

## 5. Escalation triage

| Item | Route | Priority | Reason |
|---|---|---|---|
| Join–meet impossibility theorem: no rational join–meet map separates $5A$ from $5B$ (signs $(5,7,11)\mapsto(-,+,-)$); cross-prime coupling and the 5-point gate | **Already dispatched** as W16-6P2 to 6 Pro (Strand A, 43%) | **P0** | This audit confirms the data W16-6P2 builds on (10's $W=3^+\oplus3^-\oplus5$, the entire `Compositum` quotient, the $(T^3-T)^m$ annihilator). The formal impossibility is the open ask. |
| Adelic Witness Defect probe on $y^2=x^3-2x$ (SI-01/SI-02 curve): is the disc$-\psi$ defect's extremal sign/constant achieved on $nP$? | SymPy probe (Strand B, 27%), then escalate the extremal-constant question | **P0** | 06 proves the defect is *bounded* on the orbit (local gain swallowed) but leaves extremality OPEN (*06 L636-L655* *(private archive)*). Strand B's probe runs on exactly this family. |
| Lane-C conservation class theorem (§3.2) in Lean, as the SI-09 companion to W15R-6P2 | Astra/Fable, Lean 4.34.1 | P1 | The exact kernel–image sequence and the margin $\le0$ consequence are elementary and finite; formalizes the obstruction that defeats Strand A's cross-prime hope. |
| Transport of 06's uniform comparison to the literal archive $\forall$-quantifiers (`WeilOfDiscs`/`DiscsOfWeil`) | Lean, after the probe | P2 | The orbit comparison is proved; the universal archive statements are not. |
| Number-field / general-curve transfer of the base-Frobenius-free calibration (09) | open queue | P2 | The $\mathbb F_{5^r}$ calibration is complete; the transfer is the next obstacle, with no candidate construction yet. |

**Settled here.** All five rows are scored and reproduced: 06's endpoints, table and both comparison directions; 07's reconstruction, invariants and the $a_5$ decoder; 08's class theorem, the $1225$ witness and the exponent-3 escape; 09's Jacobi calibration, equal-bidegree control and the Frobenius identification; 10's representation sequence, orientation-blindness and annihilator. **The cross-family headline for Wave 16: no local-to-global breakthrough and no cross-prime escape in 06–10 — every Lane C row confirms the Rival-B obstruction.**

## 6. Unverifiable response artifacts

**None.** Unlike Batch A, no response in 06–10 cites an external checker, verifier, or ledger file. Each response's only external digest is the TAR seal `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, which reproduces exactly against the repository TAR (§7). The five response folders hold only byte-identical `response.md` mirrors; the remaining large integers in the 06 table ($H$, numerators, denominators) are data, not digests, and all reproduce.

## 7. Custody and receipts

| Input | Bytes | SHA-256 |
|---|---:|---|
| `prompt_w15r_06_response.md` | 17125 | `53dd20ac4199cb6e3a1c7ee289a99bc2f451a87ac820bd7e067b02a351a1586d` |
| `prompt_w15r_07_response.md` | 21367 | `bc9096843305095c7d161505cc3c3d7064d206595f25eba821d043930d70132a` |
| `prompt_w15r_08_response.md` | 21742 | `28f857eaa9204ba6f390a51d90b4a62a1109bb86b6a5cf7b36204185941d2d5a` |
| `prompt_w15r_09_response.md` | 18282 | `1f801a5d42bbe87770016c65b034abfea83b219679ec358ba3cd82881d8b59a6` |
| `prompt_w15r_10_response.md` | 22412 | `da6509bdc439820df9d370dee23a4aa701ec9e1130449bb33b4d0f020b533ff2` |
| Prompts 06–10 | 11052, 8297, 7610, 7544, 8998 | `bcfbc909…`, `a6d34e92…`, `0a9c5924…`, `dad6f88b…`, `24159a13…` |
| `statements_only.tar` (41 regular members) | 346624 | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| `w15r_p0_reset_manifest_astra.md` | 15943 | `8c75aa00cb608f98d3f3c68189dec201bb6e687f2945545b43185004c570a43f` |
| `calibration/ATLAS.md` (HEAD `d5eb131`) | 11814 | `03b6856288444486fd55b4ab3cf9b0e7f9b2fb296db3544f4a5336fb3e64810d` |
| `tools/check_calibration_atlas.py` (HEAD `d5eb131`) | 51120 | `069afefe69fb98f26032e35434b07ab61d90016700cc56a5144156e4566fd274` |
| `opus_audit_w15r_06_10_check.py` (this audit) | 45427 | `0b7125b533921c6a6a5ab3ffccd49904a019029fab334f9f17b072302bdb86df` |

**Runs.**
- `uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w15r_06_10_check.py`: **PASS 9/9 stages in 0.67 s** (wall 0.96 s at load 7.4). Each stage runs under its own 15 s alarm.
- `--selftest`: **14/14** mutation and resume controls in 0.85 s. The checkpoint is written and resumed with identical facts, and a corrupt checkpoint falls back to a fresh run.
- `--checkpoint FILE --resume` reuses PASS stages only while the SHA-256 of every pinned input and of the script is unchanged.

**Privacy.** The verifier's `privacy` stage scans the verifier, this report and the wiki entry for home, volume and temporary paths, sandbox links, e-mail addresses, host and account names, and conversation identifiers: **0 hits**.
