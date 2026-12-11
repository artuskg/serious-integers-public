# Opus audit of W17-6P1: Bolza 11/8, the 277.a.277.1 lattices, the collision kill test and five dyadic additive types

**Audited object.** The *W17-6P1 response* *(private archive)* to the [Wave 17 Phase-IV prompt](web_ui_prompts/prompt_w17_6p1_6pro_berkovich_z1_law_and_g2_bridge.md#L72-L93), read at pinned commit `f8a6ce8`. The four context files (prompt, [Astra polewindow lattice](astra_w17_polewindow_graded_lattice.md#L87-L170), [Astra wild-Mason/Frey table](astra_w17_wild_mason_and_frey_rival3p.md#L181-L190), [Astra tame alpha audit](astra_w17_audit_carbon_and_tame_alpha.md#L255-L263)) have the same Git blobs at the pin and at the end of the audit.

**Method.** Every claim was re-derived by hand. Every claim that can be checked by exact arithmetic is also re-checked by the staged verifier [opus_audit_w17_6p1_check.py](../checks/opus_audit_w17_6p1_check.py#L1-L42). It uses rational arithmetic, exact MacLane chains, residual polynomials factored over F_2, Gröbner bases modulo 2 and 277, and a cell engine whose inequality tests hold in every ordered value group. No Lean was run and `.lake` was not touched.

**Holdout.** The sealed H1 holdout was not touched. Both sealed Weierstrass tuples are refused before any arithmetic by the [curve constructor and Tate routine](../checks/opus_audit_w17_6p1_check.py#L326-L354). The self-test exercises that guard on a harmless stand-in tuple, never on the sealed ones.

## Executive verdict

| # | Claim in the response | Verdict | Basis |
|---:|---|---|---|
| 1 | Bolza \(\alpha_2(dx/2y)=\alpha_2(x\,dx/2y)=11/8\) (*L3-L7* *(private archive)*, *L375-L388* *(private archive)*) | **VERIFIED** | Lower and upper bounds both certified (Block 1). Post-pin Astra `2c91ccb` reaches the same value independently. |
| 2 | Bolza all-valuation upper cover \(\{y,U,V\}\) | **VERIFIED** | 13-cell partition valid in every ordered value group, with all residue cases over any characteristic-2 residue field. |
| 3 | Bolza matching lower valuation \(w_*(z,U,V)=(1/2,5/4,21/8)\), gains \(3/2,11/8,11/8\) | **VERIFIED** | Key polynomial \(V\) (residual \(t^2+t+1\)); inseparable \(U\)-extension; min rule cross-checked against the norm. No residue equation is differentiated. |
| 4 | Bolza lattice \(\mathcal L_{m,N}\) for every \(m\) and \(N\le3m\), the \(m\le4\) table, and dimensions \(2,3,5,7\) / \(2,5,8,11\) (*L390-L417* *(private archive)*) | **VERIFIED** | Necessity from orthogonality. Sufficiency from generator inequalities with budget 3 in all 13 cells. The table matches exactly. |
| 5 | Bolza tangent ideal \(2^{\lceil(23k+7i)/8\rceil}\) with limit \(23/32\), and the \((0,0)\) exponent \(25/64\) (*L419-L435* *(private archive)*) | **VERIFIED** | Exact formula, proved in general and checked for \(m\le400\). The \((0,0)\) exponent lies in \([25m/64,\,25m/64+29/8]\). |
| 6 | Local cusp cutoff \(a<m\); finite-mass dimensions \(2,4,7,10\) (*L598-L616* *(private archive)*) | **VERIFIED** | Polar integral and \(\ell((3m-1)\infty)\). |
| 7 | Bolza stable-reduction/radius comparison is OPEN (*L439* *(private archive)*) | **QUALIFIED** | The radius \(2^{1/4}\) and the two-component stable fibre are already recorded in [wiki B341](../../wiki/pages/10-verified-building-blocks.md#L1852-L1854). Only the requested norm comparison is open, and the response does not deliver it ([prompt L77](web_ui_prompts/prompt_w17_6p1_6pro_berkovich_z1_law_and_g2_bridge.md#L77-L77)). |
| 8 | 277.a.277.1 is smooth at 2; at 277 it has a unique nonsplit node \((22,101)\) of thickness 1 (*L457-L469* *(private archive)*) | **VERIFIED** | Gröbner bases, tangent discriminant 153 (a nonsquare), and \(F(22,101)=277\cdot4106\). |
| 9 | 277 canonical lattice at both primes for every \(m\) (*L471-L495* *(private archive)*) | **VERIFIED** | Membership checked for \(m\le8\); the dimension count matches. The all-\(m\) statement follows from the regular-model integrality argument (Block 2). |
| 10 | 277 pointed lattices for both infinity marks, and \(H_{5,7}=x^7y+x^6\) (*L497-L533* *(private archive)*) | **VERIFIED** | Integral recurrence, membership for \(m\le8\) at both marks (via the involution), count \(3m-1\), no corrections for \(m\le4\). |
| 11 | \([4,5]\) normalization \(f=xy\), \(g=x^2y+x\); orders \(4..8\); literal `IsDisc 2` at \(\mu=1\) (*L535-L551* *(private archive)*) | **VERIFIED**, integral-closure clause **QUALIFIED** | Identities and the monic integral Laurent expansions are checked. The integral closure of \(R[f,g]\) is not checked (List A). |
| 12 | Collision counterexample \(y^2+y=x^5-13x\), \(P=(0,0)\), \(Q=(2,2)\): \(h^1=2\) for every \(n\ge0\) (*L565-L588* *(private archive)*) | **VERIFIED** | Good reduction, collision, distinct blow-up directions, normalization sequence. This confirms the response's refutation of collision-invariant vanishing. |
| 13 | Sufficient correction \(\deg(L|_Z)>2p_a(Z)-2\) for all connected reduced \(Z\); two elliptic components give \(h^1=1\) (*L590-L596* *(private archive)*) | **VERIFIED** | Duality and support argument. Correctly fails at \(Z=C_0\). |
| 14 | Five additive types IV, IV\*, \(I_0^*\), \(I_1^*\), III\* with \(\alpha=1/3,2/3,5/6,3/4,1\) and \((v\Delta,f,\mathrm{Sw})\) as tabulated (*L209-L213* *(private archive)*) | **VERIFIED** | Own Tate algorithm, the archive's literal Tate forms, symbolic covers, and lower valuations (Block 4). |
| 15 | IV and IV\* cannot have positive Swan conductor over \(\mathbb Q_2\) (*L217-L221* *(private archive)*) | **VERIFIED** | Symbolic: \(v(\Delta)=4\), resp. \(8\), is forced, so \(f=2\). |
| 16 | III\* excess \(\alpha-(v\Delta+\mathrm{Sw})/12=1/12\) | **VERIFIED** | Reproduces the excess of Astra `02e4a64`'s \(E_{8,1}\) on a non-isomorphic curve (\(\Delta=-2^{10}\cdot31\) versus \(2^{10}\cdot3^4\)). |
| 17 | Seven supplied thresholds, including the three unaudited leads (*L200-L215* *(private archive)*) | **VERIFIED** | Tate data for all seven. Covers and lower valuations for all seven, via the families below. |
| 18 | Full graded lattices on all twelve elliptic examples, every \(m\) (*L29* *(private archive)*, *L198* *(private archive)*) | **QUALIFIED** | The printed formulas (\(E_1\) and the odd-\((A,B)\) family) are verified for every \(m\). The verifier also certifies \(x^3-2x\), \(x^3+4x\) and the denominator-six family. No formula is printed for \(x^3-x+2\) or the five new types (List A). |
| 19 | Uniqueness of the maximum fails on \(y^2=x^3+4x\) (at least two type-2 maxima) (*L24* *(private archive)*, *L331* *(private archive)*) | **VERIFIED** (understated) | Two explicit maximizers plus five more on one ray. Post-pin Astra `a06a9be` proves a whole interval of them. |
| 20 | The maximum is unique for \(E_1\) and for the odd-\((A,B)\) family (*L329* *(private archive)*) | **QUALIFIED** | Not verified. The printed text gives only a one-line sketch (List A). |
| 21 | Derivation-module law \(h\omega^m\) logarithmic at \(W\iff h\in J_D(W)^m\), all ranks (*L110-L138* *(private archive)*) | **VERIFIED** | The proof is complete as printed. |
| 22 | Attained Berkovich maximum and finite strict covers (*L140-L162* *(private archive)*) | **VERIFIED** | Standard upper semicontinuity and compactness. It covers rank-one points only; higher-rank coverage comes from the worked partitions. |
| 23 | Single-valuation lattice certificate criterion (*L164-L192* *(private archive)*) | **VERIFIED** | It is the criterion the verifier implements. |
| 24 | `IsLogarithmic` \(\iff\) `IsIntegralForm` for rational pluriforms under the stated Laurent embedding (*L194* *(private archive)*) | **VERIFIED** | Checked against the archive definitions: restriction gives one direction, and extending a valuation ring (Chevalley) gives the other. |
| 25 | Regular semistable theorem (*L487-L495* *(private archive)*) | **QUALIFIED** | The node step \((DX,DY)=(X,Y)\) is computed. The general theorem is only sketched. |
| 26 | Filtered-inertia formula refuted by the 2-isogeny \(E_1\to E_6\), excesses \(3/8\) and \(1/4\) (*L333-L364* *(private archive)*) | **VERIFIED** | Already certified in the [ledger record](../../STRENGTH_LEDGER.md#L53-L53). Both pointwise \(\rho\) values and the uniqueness of the lift are re-derived. |
| 27 | Evaluation exponents \(11/32\), \(5/8\) at \((-1,1)\), and \(1/2\) at \((0,0)\) (*L276-L325* *(private archive)*) | **VERIFIED** | Exact for \(m\le400\), with general bounds. |
| 28 | 33 archive anchors (*L86-L106* *(private archive)*) | **VERIFIED** | Every anchor line matches the TAR member. |
| 29 | "3,387 positive checks; 50 rejected mutations" and the package SHA-256 values (*L620-L664* *(private archive)*) | **QUALIFIED** | Unverifiable: the package is not in the repository. |
| 30 | Gate C ledger with five anchors (*L39-L71* *(private archive)*) | **QUALIFIED** | It follows the prompt's five-anchor list ([prompt L19](web_ui_prompts/prompt_w17_6p1_6pro_berkovich_z1_law_and_g2_bridge.md#L19-L19)). The pinned [ledger](../../STRENGTH_LEDGER.md#L14-L21) has six anchors; `ANCHOR-GEOM` is added below. |

No claim of the response is refuted. Its own refutations (rows 12, 15, 19 and 26) are confirmed.

## Gate C strength ledger

The anchors are the six of the pinned [STRENGTH_LEDGER.md](../../STRENGTH_LEDGER.md#L14-L21). The ledger is unchanged between the pin and the end of this audit. "No arrow" means no implication to or from the anchor beyond trivial weakening: an unconditional theorem follows from any hypothesis. The response writes that weakening as "\(\Rightarrow T\)" in each column. Under [operating rule 1](../../STRENGTH_LEDGER.md#L5-L8), these rows earn credit as unconditional sub-theorems, not as anchor reductions.

| Result (this audit) | Strength | ABC | AXD | ERH | ARTIN | DED | GEOM | Obligation |
|---|---|---|---|---|---|---|---|---|
| Bolza \(11/8\), all-degree lattice for \(N\le3m\), \(23/32\), \(25/64\) (verified) | Unconditional (`ZFC =>`) | no arrow | no arrow | no arrow | no arrow | no arrow | No arrow. It supplies an exact vertical log lattice of the kind `GEOM-INTERFACE` compares. | `OBL-Z1-LATTICE` (first genus-2 instance) |
| 277.a.277.1 canonical and pointed lattices at 2 and 277; \([4,5]\) normalization; `IsDisc 2` at \(\mu=1\) (verified; integral closure qualified) | Unconditional (`ZFC =>`) | no arrow | no arrow | no arrow | no arrow | no arrow | No arrow. The node at 277 fails the `Smooth O B` premise of the smooth-place predicates in `HeightConjecture.lean`. | `OBL-Z3-BRIDGE` |
| Collision counterexample (\(h^1=2\) for every \(n\)) and subcurve-degree criterion (verified) | Unconditional (`ZFC =>`); narrow-class impossibility for collision-invariant single-section \(H^1\) vanishing | no arrow | no arrow | no arrow | no arrow | no arrow | no arrow | `OBL-Z3-BRIDGE` (Carbon `P0-1` closed negatively) |
| Five additive types; Swan-zero forcing for IV and IV\*; III\* excess \(1/12\) (verified) | Unconditional (`ZFC =>`) | No arrow; these curves lie outside the semistable \(16\mid abc\) class | No arrow; Rival 3′ is already closed ([ledger](../../STRENGTH_LEDGER.md#L50-L50)) | no arrow | no arrow | no arrow | no arrow | `OBL-Z1-LATTICE` |
| \(E_6\) maximizer non-uniqueness, including a ray of maxima (verified, strengthened) | Unconditional (`ZFC =>`); narrow-class impossibility of a unique maximizer | no arrow | no arrow | no arrow | no arrow | no arrow | no arrow | `OBL-Z1-LATTICE` (solver design) |
| Derivation-module law and `IsLogarithmic`/`IsIntegralForm` dictionary (verified) | Unconditional (`ZFC =>`) | no arrow | no arrow | no arrow | no arrow | no arrow | No arrow; an interface identity between archive predicates | `OBL-Z1-LATTICE`, `OBL-GEOM` |
| Archimedean cusp cutoff \(a<m\) (verified) | Unconditional (`ZFC =>`) | no arrow | no arrow | no arrow | no arrow | no arrow | no arrow | `OBL-Z3-BRIDGE` |
| Total solver; Bolza radius/norm comparison; global positivity \(\Rightarrow\) Sharp Mordell | OPEN | ? | ? | ? | ? | ? | ? | — |

**Foundational Leverage.** W17-6P1 turns the two genus-two dyadic benchmarks into exact, finitely certified objects: Bolza's \(\alpha_2=11/8\) with its all-degree lattice for pole budgets up to \(3m\), and the 277.a.277.1 lattices at both primes. Its smooth dyadic collision counterexample forces a subcurve-degree hypothesis into any marked \([2g,2g+1]\) pole-window theorem. Together these remove the local genus-two uncertainty in `OBL-Z1-LATTICE` and `OBL-Z3-BRIDGE`, while every anchor, including `ANCHOR-ABC` via Sharp Mordell, still waits on the missing global positivity bound.

## Block 1 — Bolza \(y^2=x^5-x\) at \(p=2\)

**Lower valuation** ([verifier](../checks/opus_audit_w17_6p1_check.py#L654-L686)). The construction uses \(z=x-1\) and \(V=z^4+2z^2-4z+4\):

- **Key polynomial.** Over \([v_0;z\to1/2]\) the residual polynomial of \(V\) in \(t=\overline{z^2/2}\) is \(t^2+t+1\), which is irreducible over \(\mathbb F_2\). Also \(\deg V=4=e_1\deg R\), and the first-stage value 2 is below \(21/8\). So \(w_*=[v_0;z\to1/2;V\to21/8]\) is a valid MacLane chain with value group \(\tfrac18\mathbb Z\).
- **The \(U\)-extension.** With \(U=y-2\), \(U(U+4)=N=x^5-x-4\). The \(V\)-adic division gives \(N=(z+5)V+8z^3+4z^2+20z-24\), so \(\operatorname{in}(N)=\operatorname{in}(20z)\) has value \(5/2<2v(4)\). Hence \(w(U)=5/4\in\Gamma\). The normalized residue has an odd \(\tau\)-exponent, so it is a nonsquare. The extension is the unique, purely inseparable one, and the rule \(w(a+bU)=\min(v(a),v(b)+5/4)\) holds.
- **Cross-check of the min rule.** The verifier compares it with \(\tfrac12v(a^2-4ab-b^2N)\) on 16 random or adversarial (tie-forcing) pairs. It also checks multiplicativity on 16 products.
- **Gains.** \(z\), \(U\), \(V\) gain \(3/2\), \(11/8\), \(11/8\). Leibniz on the orthogonal basis \(z^iV^kU^j\) (\(i<4\), \(j<2\)) and the quotient rule give \(\rho(w_*)=11/8\). Since \(w_*(x)=0\), the same holds for \(x\,\omega\).
- **Residue degree.** The residue tower \(\mathbb F_4\), then two inseparable quadratics, has total degree \(8=[K:\mathbb Q(V)]\). This is the response's "degree eight" (*L384* *(private archive)*) and Astra's post-pin \(A^2+A+1=0\), \(X^2=A/T\), \(Z^2=X\) ([Astra 2c91ccb](astra_w17_valuegroup_genus2_d0_and_cover_archimedean.md#L89-L93)).

**Upper cover** ([table](../checks/opus_audit_w17_6p1_check.py#L687-L761)). There are three partitions, with automatic gap and overlap checks.

| Cell | Witness | Value range |
|---|---|---|
| \(w(x)<0\) | \(y\) | \(3a/2<0\) |
| \(w(x)>0\) | \(y\) | \(-a/2<0\) |
| \(w(x)=0\), \(w(z)\in\{0\},(0,\tfrac12),(\tfrac12,1),\{1\},(1,\infty)\) | \(y\) | \(\le 1\) |
| \(w(z)=\tfrac12\), \(t\) generic (any residue field of characteristic 2) | \(y\) | \(1\) |
| \(w(z)=\tfrac12\), \(t=1\) (the residue of \(y^2\) vanishes) | \(y\) | \(\le1\) |
| \(w(z)=\tfrac12\), \(t^2+t+1=0\), \(b=w(V)\in(2,\tfrac52)\), \(\{\tfrac52\}\), \((\tfrac52,\tfrac{21}8)\) | \(U\) | \(b/2\), \(\le5/4\), \(b-5/4\): all \(<11/8\) |
| \(w(z)=\tfrac12\), \(t^2+t+1=0\), \(b\ge21/8\) | \(V\) | \(4-b\le11/8\) |

- **Supremum.** It is \(11/8\) for \(\omega\) and for \(x\,\omega\); for \(x\,\omega\) the witness values are shifted by \(-w(x)\). Every cell inequality is an affine form in the cell parameter checked at closed or open endpoints, so it holds in every ordered divisible value group, of any rank.
- **Residue cancellation.** Cancellation is handled by exact residual polynomials. In the generic cell the verifier asserts that every irreducible factor (other than \(t\)) of the residual polynomials of \(y^2\), \(Dy\) and \(V\) is \(t+1\) or \(t^2+t+1\). Removing \(t^2+t+1\) from the split list is a self-test mutation, and it is rejected.

**Lattice for every \(m\) and \(N\le3m\)** ([verifier](../checks/opus_audit_w17_6p1_check.py#L762-L821)):

- **Necessity** follows from orthogonality at \(w_*\).
- **Sufficiency.** In every cell, for every lower-bound form and every witness form, each generator \(g\in\{z,U,V\}\) with pole order \(d_g\in\{2,5,8\}\) satisfies \(w(g)-w_*(g)+\tfrac{d_g}{3}(11/8-r)\ge0\). The budget 3 comes from \(\sum n_gd_g\le N\le3m\). A budget of \(4m\) is a rejected mutation.
- **Table and dimensions.** The \(m=1..4\) table matches entry for entry, with dimensions \([2,2],[3,5],[5,8],[7,11]\). Basis counts equal \(\ell(N\infty)\) for \(N<40\).

**Evaluations.**

- **Tangent.** The basis element of pole order exactly \(2m\) is unique: \(z^{m\bmod4}V^{\lfloor m/4\rfloor}\), because \(j=1\) would give odd order. Its leading coefficient is \(1\), since \(\omega/(-t^2dt)=(x^4-1)^2/(x^4(x^4+3))\to1\). Its exponent is \(\lceil(11m-4i-21k)/8\rceil=\lceil(23k+7i)/8\rceil\) for \(m=4k+i\), which proves the response's formula. The limit is \(23/32\).
- **At \((0,0)\).** Here \(z\mapsto-1\), \(U\mapsto-2\), \(V\mapsto11\), so the exponent is \(\min(e+j)\). The constraint \(21k\le21(3m-2i-5j)/8\) gives \(e+j\ge(25m+10i+89j)/64\ge25m/64\). Taking \(i=j=0\), \(k=\lfloor3m/8\rfloor\) gives at most \(25m/64+29/8\). The limit is \(25/64\).
- **Cusp.** The mass \(\int_0^\varepsilon r^{1-2a/m}dr\) is finite iff \(a<m\). For \(N=3m-1\) the dimensions are \(2,4,7,10\).

**Radius.** The response leaves the stable-model/radius relation open, although the prompt asked for it. The record already has \(R_2(\infty)=2^{1/4}\) attained, with stable fibre two supersingular elliptic curves meeting at a node ([B341](../../wiki/pages/10-verified-building-blocks.md#L1852-L1854)). Post-pin, Astra gives stable cost 1 for both differentials ([2c91ccb](astra_w17_valuegroup_genus2_d0_and_cover_archimedean.md#L11-L11)). The precise norm comparison between \(23/32\) and the radius remains open, and the response correctly declines to subtract \(1/4\).

## Block 2 — 277.a.277.1 at \(p=2\) and \(p=277\)

**Model** ([verifier](../checks/opus_audit_w17_6p1_check.py#L1475-L1519)):

- \(\operatorname{disc}(h^2+4f)=2^{12}\cdot277\).
- Both points at infinity are smooth modulo 2 and 277, and the affine chart is smooth modulo 2.
- Modulo 277 the singular locus has reduced Gröbner basis \(\{x-22,\ y-101\}\).
- The tangent form is \(120X^2+112XY+Y^2\) with discriminant 153, and \(153^{138}\equiv-1\pmod{277}\), so the node is nonsplit.
- \(F(22,101)=1137362=277\cdot4106\) with \(277\nmid4106\), so the thickness is 1 and the total space is regular.
- The Hessian determinant \(4\cdot120-112^2\not\equiv0\), so \((F_x,F_y)=(X,Y)\) at the node by Nakayama. This is the derivation-ideal equality \((DX,DY)=(X,Y)\) of *L491-L495* *(private archive)*.
- \(2y+h\) has a pole of order exactly 3 with leading coefficient \(\pm1\) at \(P_0\) and at \(P_-\). So \(\omega\) vanishes simply, with unit coefficient, along both sections, and \(x\omega\) is a unit tangent form.

**Canonical lattice.**

- For \(m\le8\) every \(x^i\) (\(i\le m\)) and \(x^jy\) (\(j\le m-3\)) lies in \(L(m(P_0+P_-))\). The count is \(2m-1\) for \(m\ge2\) and \(2\) for \(m=1\), equal to \(h^0(mK)\).
- **Integral structure, every \(m\), both primes.** The affine chart is a regular relative plane curve, so \(dx/F_y\) generates its dualizing sheaf. A section is integral iff \(h=a(x)+b(x)y\) with \(a,b\in\mathbb Z_p[x]\). Codimension-two points at infinity add no condition on a normal scheme.
- Pole bookkeeping at \(P_0\) and \(P_-\) (where \(y\) has orders \(+1\) and \(-3\)) rules out cancellation, so the basis is exactly the stated one.
- The adelic "all valuation" form of the claim uses the response's regular semistable theorem (row 25).

**Pointed lattices** ([verifier](../checks/opus_audit_w17_6p1_check.py#L1520-L1542)):

- **The series.** \(s(u)\) solves \(u^4s^2+(1+u+u^2+u^3)s+1+u=0\) to order 56, with integer coefficients (the constant term of \(H\) is a unit), \(c_r=s_{r-1}\) and \(c_1=-1\).
- **Mark \(P_-\).** For \(m\le8\), every \(x^i\) and \(H_{m,j}\) (\(j\le2m-3\)) lies in \(L(mP_0+2mP_-)\). The count is \(3m-1=\dim\). There are no corrections for \(m\le4\), and \(H_{5,7}=x^7y+x^6\).
- **Mark \(P_0\).** The involution \(y\mapsto-h-y\) maps every basis element into \(L(2mP_0+mP_-)\) (checked for \(m\le8\)).
- **Integrality** follows exactly as for the canonical lattice, because the corrections \(c_rx^{j-r}\) have integer coefficients and degrees above \(m\).

**\([4,5]\) normalization** ([verifier](../checks/opus_audit_w17_6p1_check.py#L1543-L1556)).

- \(x=g/(f+1)\) and \(y=f(f+1)/g\) hold in the function field.
- The five functions \(-xy,\ -(x^2y+x),\ y^2,\ xy^2,\ x^2y^2\) are regular at \(P_0\). Their expansions at \(P_-\) are monic and integral, with orders \(4..8\).
- Hence the literal `IsDisc 2` window \([2g,4g]=[4,8]\) holds at \(\mu=1\) at both primes.
- The integral-closure sentence of *L545* *(private archive)* is not checked.

## Block 3 — Collision kill test (Carbon `P0-1`)

**The curve** ([verifier](../checks/opus_audit_w17_6p1_check.py#L1559-L1588)). Take \(C:y^2+y=x^5-13x\).

- The genus-two discriminant \(2^{-12}\cdot16\cdot\operatorname{disc}(4x^5-52x+1)\) is odd, and both charts are smooth modulo 2. So the proper model is smooth over \(\mathbb Z_2\).
- \(P=(0,0)\) and \(Q=(2,2)\) lie on \(C\) and agree modulo 2.
- \(F_y(0,0)=1\), so \((2,x)\) are local parameters at the common point. The directions of \(P\) (\(x=0\)), \(Q\) (\(x=2\)) and the fibre (\(2=0\)) are \([1:0]\), \([1:1]\), \([0:1]\), which are distinct.
- After one blow-up the fibre is \(C_0+E\), with \(C_0\cdot E=1\), multiplicity one and \(p_a=2\). Both marks meet \(E\) at distinct smooth points away from the node.

**The counterexample.**

- The normalization sequence gives \(H^1(C_s,\mathcal O(nP_s))\cong H^1(C_0,\mathcal O)\), so \(h^1=2\) for every \(n\ge0\).
- \(P\) is not a Weierstrass point (\(y(P)=0\ne-1/2\)). So the generic fibre has functions with sole poles of orders 4 and 5 at \(P\): the \([2g,2g+1]\) hypothesis holds generically, while the special-fibre vanishing fails for every \(k\).
- This is exactly the kill criterion of [prompt L81-L84](web_ui_prompts/prompt_w17_6p1_6pro_berkovich_z1_law_and_g2_bridge.md#L81-L84). It shows that the integral-special-fibre hypothesis of the record's [B342](../../wiki/pages/10-verified-building-blocks.md#L1856-L1858) cannot be dropped once marks collide.

**The correction.**

- \(\deg(L|_Z)>2p_a(Z)-2\) for every connected reduced subcurve is sufficient. Suppose \(H^1(L)\ne0\). A nonzero dual section of \(\omega\otimes L^{-1}\), restricted to its support \(Z\), is a generically nonzero section of \(\omega_Z\otimes L^{-1}|_Z\) on every component of \(Z\). So \(\deg L|_Z\le2p_a(Z)-2\).
- It excludes \(Z=C_0\) (\(0\not>2\)), as it must.
- For two elliptic components meeting at one node, with the pole on one of them, \(h^1=1\).

## Block 4 — Five dyadic additive types

**Tate and Ogg** ([own Tate algorithm](../checks/opus_audit_w17_6p1_check.py#L822-L910), [archive forms](../checks/opus_audit_w17_6p1_check.py#L1611-L1678)):

| Curve | Type, \(v\Delta_{\min}\), \(f\) | Archive Tate form holds literally | Swan | Lower valuation | Extension | Gains | \(\alpha\) | Excess |
|---|---|---|---:|---|---|---|---:|---:|
| \(y^2+2y=x^3\) | IV, 4, 2 | `typeIV` | 0 | \([x\to2/3]\) | \(y\) at 1, Artin–Schreier | \(1/3,1/3\) | \(1/3\) | 0 |
| \(y^2+4y=x^3\) | IV\*, 8, 2 | `typeIVStar` | 0 | \([x\to4/3]\) | \(y\) at 2, Artin–Schreier | \(2/3,2/3\) | \(2/3\) | 0 |
| \(y^2+4y=x^3+8\) | \(I_0^*\), 8, 4 | `typeIStar 0` | 2 | \([x\to7/6]\) | \(y\) at \(3/2\), inseparable | \(5/6,5/6\) | \(5/6\) | 0 |
| \(y^2+4y=x^3+2x^2+8x\) | \(I_1^*\), 8, 3 | `typeIStar 1` | 1 | \([x\to5/4]\) | \(y\) at \(7/4\), inseparable | \(3/4,3/4\) | \(3/4\) | 0 |
| \(y^2+2xy=x^3+8x\) | III\*, 10, 3 | `typeIIIStar` | 1 | \([x\to3/2;\,x^2+8\to7/2]\) | \(y\) at \(5/2\), Artin–Schreier | \(1,3/2,1\) | \(1\) | \(1/12\) |

**Checks behind the table.**

- **Tate data.** Our own implementation of Tate's algorithm reproduces the response's \((\text{type},v\Delta,f)\) on all twelve rows and on Astra's \(E_{8,1}\) (III\*, 10, 3). The component counts 3, 7, 5, 6, 8 give Ogg's \(f\).
- **Swan-zero forcing.** In the archive's IV form, \(\Delta+27b_6^2\equiv0\pmod{2^6}\) and \(v(b_6)=2\), so \(v(\Delta)=4\). In the IV\* form the congruence holds modulo \(2^9\) and \(v(b_6)=4\), so \(v(\Delta)=8\). In both cases \(f=2\) and the Swan conductor is 0 ([verifier](../checks/opus_audit_w17_6p1_check.py#L988-L1006)).
- **Upper bounds.** Each type has a symbolic partition over \(w(x)\), with witnesses \(y\) and \(x\); for III\* the witnesses are \(Y=y+x\) and \(x\). Each supremum equals the tabulated \(\alpha\).
- **Corrupted III\* values.** Values of \(11/12\) and \(13/12\) for III\* are rejected by the self-test.

**Agreement with the record.**

- The IV and IV\* values and weights equal the tame rows of [Astra's tame table](astra_w17_audit_carbon_and_tame_alpha.md#L255-L263) (\(1/3\) with weights \((2/3,1)\); \(2/3\) with \((4/3,2)\)), as Swan zero predicts.
- The \(I_0^*\), \(I_1^*\) and III\* values equal [Astra `02e4a64`'s wild Frey rows](astra_w17_wild_mason_and_frey_rival3p.md#L185-L190) with the same \((v\Delta,f,\mathrm{Sw})\).
- The III\* curve has \(\Delta=-2^{10}\cdot31\) (conductor \(2^3\cdot31\)), while \(E_{8,1}\) has \(\Delta=2^{10}\cdot3^4\) (conductor 24). The signs differ, so the curves are not isomorphic, and the \(+1/12\) excess recurs on a second III\* curve.
- The verifier re-certifies \(E_{8,1}\) itself (\(\alpha=1\), the same chain after \(y=Y-X\)).

**Lattices.** The response prints no lattice formula for these five types. The scalar cover \(\{Y,x\}\) for III\* is not enough for the §2.3 lattice inequalities on \(0<w(x)<3/2\), where both witnesses have rate 1. Adding \(y\) (rate \(w(x)/2\) there and \((3-w(x))/2\) on \((3/2,3)\)) repairs the open cells by hand. The point cell \(w(x)=3/2\) with its residue sub-cases is unchecked (List A).

## Further items

- **\(E_6\) maxima** ([verifier](../checks/opus_audit_w17_6p1_check.py#L1176-L1221)):
  - \(\zeta=[x-2\to7/4]\) with \(z=y-2x\) at \(9/4\) (inseparable) has \(\rho=5/4\). This matches the response's chart \(w(x+2)=7/4\), \(w(y-4)=9/4\).
  - A second point is \([\zeta;\ \phi'=d^4+32d^2-128\to8]\) with \(T=y-(2x+d^3/8)\) at \(11/4\) (inseparable). Its gains are \(d\ 5/4\), \(T\ 3/2\), \(\phi'\ 9/4\).
  - Five further depths \(\lambda\in\{29/4,15/2,31/4,33/4,17/2\}\) also maximize, with \(\phi'\)-gain \(41/4-\lambda\). Here \(T=hd^3/8\) for \(h=8z/d^3-1\). So \(c=w(h)=\mu-9/4\) and \(\lambda=2c+7\): this is the post-pin ray of [Astra a06a9be §6](astra_w17_maclane_alpha2_solver.md#L216-L229) for \(c\in(0,3/4]\).
  - The response's "at least two" is true but understated.
- **2-isogeny.**
  - \(\phi^*(dX/2Y)=dx/2y\).
  - The image of the \(E_1\) maximum has \(\rho=7/8\) on \(E_6\): restriction can only raise \(\rho\), and the witness \(X-6\) gives \(7/8\).
  - The lift \([z\to1/2;\ z^2-2\to7/4]\), with \(T\) at \(9/8\) (ramified), has \(\rho=5/8\).
  - Its ramification index over \(\zeta\) is \(8/4=2=[K(E_1):K(E_6)]\), so the lift is unique. The residue of \((X-2)^4/2^7\) is transcendental, so the restriction is \(\zeta\).
  - The excesses are \(3/8\) and \(1/4\), and the discriminant shift is \(1/2\).
- **\(E_1\) lattice versus Astra `b187548`.**
  - The verifier proves the lattice with Astra's two-witness partition \(\{u,h\}\), which is smaller than the response's six witnesses.
  - The response's chain uses \(J=z^2+2\) and Astra's uses \(h=3d^2-8d+2\). Since \(v_1(J-h/3)=5/2>17/8\), the two are equivalent key polynomials, so \(w_*\) and the lattices coincide for every \(m\). The bases agree explicitly for \(m\le14\).
  - \(e_m=\lceil(7m-17\lfloor m/4\rfloor-s_{m\bmod4})/8\rceil\) holds for \(m\le400\), with limit \(11/32\).
- **Other rows** ([verifier](../checks/opus_audit_w17_6p1_check.py#L1224-L1408)):
  - The odd-\((A,B)\) family has a symbolic cover and lattice (\(w(2A)=w(2B)=1\), \(w(A+3B)\ge2\)). Its lower valuation is checked on four \((A,B)\) pairs, and its key \(x^2-2x+2B\) is equivalent to Astra's \(x^2+2x+2\).
  - The denominator-six family has a symbolic cover and lattice; its lower valuation is checked on seven members.
  - \(x^3-2x\) gives \(5/4\), with a ramified \(y\) and lattice; \(x^3-x+2\) gives 1, with an inseparable \(y\) at \(3/4\).
- **General statements.**
  - The derivation-module law is complete as printed: take the factor of least valuation, and every product lies in \(Wq^m\).
  - The Berkovich maximum is the standard u.s.c. plus compactness argument.
  - The dictionary holds against the *archive definitions* *(private archive)*: `IsIntegralForm` quantifies over valuation subrings of the Laurent field, and Chevalley extension plus \(u\in\operatorname{Frac}(A)\) give both directions.

## List A — technical uncertainties (each a small Carbon/Fable spot-check)

1. **\(E_1\) uniqueness of the maximum** (*L329* *(private archive)*). Not checked. The test is to rule out points below \(w_*\) on the \(J\)-ray via a separable residual minimal polynomial.
2. **Odd-\((A,B)\) uniqueness of the maximum.** Same status.
3. **The response's six-witness \(E_1\) set** (*L270-L274* *(private archive)*). Not reconstructed; the verifier proves the bound with Astra's two witnesses.
4. **No printed lattice formula** for \(x^3-x+2\), IV, IV\*, \(I_0^*\), \(I_1^*\) or III\* (*L198* *(private archive)*). For III\*, the cell \(w(x)=3/2\) with residue cases \(t\ne1\) and \(t=1\) (sub-parameter \(w(x^2+8)>3\), split beyond \(7/2\)) needs a witness table.
5. **Integral closure of \(R[f,g]\)** equal to the regular model minus \(P_-\) (*L545* *(private archive)*). Unchecked.
6. **Residual normalizations.** "\(X^2=1/t,\ U^2=X^5\)" (*L244-L248* *(private archive)*) and "\(U^2=t^5\)" (*L256* *(private archive)*) were not matched to explicit monomials. Only the inseparability they encode is certified (for \(E_6\): \(U=\overline{zd^9/2^{18}}\) gives \(U^2=t^5\) by hand).
7. **Bolza "degree eight" tower.** Hand-checked only, consistent with Astra post-pin. The verifier certifies its two ingredients (the \(\mathbb F_4\) key and the inseparable \(U\)), not the count.
8. **277 lattices for all \(m\).** These rest on the structural integrality argument. Membership is computed only for \(m\le8\), with a 60-term Laurent series.
9. **The general regular semistable theorem** (*L489* *(private archive)*) is a sketch. Only the nonsplit-node ideal equality is computed; smooth-point and marked-section cases are by hand.
10. **Rank-one compactness** (*L140-L162* *(private archive)*) does not by itself cover higher-rank valuation rings. Higher-rank coverage of every worked example comes from the cell tables.
11. **Base field.** The verifier works on \(\mathbb Q(x)\) with \(v_2\). Transfer to \(\mathbb Q_2\)-coefficients is by density and continuity of the min rule (standard, not separately checked).
12. **Collision intersection data and \(h^1\).** \(C_0\cdot E=1\), \(E^2=-1\), multiplicity one, and the normalization-sequence counts are encoded by hand rather than computed from a blown-up model.
13. **Choice of frame.** The evaluation exponents \(23/32\), \(25/64\), \(11/32\), \(5/8\) and \(1/2\) are verified only in the response's frames (\(\omega^m\) at the stated points).
14. **\(T_3\) isomorphism.** The isomorphism of integral \(\mathbb Z_3\)-Tate modules under the 2-isogeny, and the pullback \(\phi^*(mO)=m(O+T)\), are standard but not computed.
15. **"3,387 positive checks / 50 rejected mutations"** and both package SHA-256 values are unverifiable: the package is not in the repository.
16. **The \(y^2+qy=x^3\) family** (*L633* *(private archive)*) is not printed. Only its instances \(q=2,4\) are checked.
17. **Coverage of the \(E_6\) segment.** The six depths are certified individually. The closed interval \(c\in[0,5/4]\) and other rays rest on Astra `a06a9be`.
18. **Tate-routine coverage.** My \(I_m^*\) subprocedure is exercised only at \(m=1,3\). Even \(m\) is untested here.
19. **Prompt-ledger mismatch.** The prompt still marks \(x^3+4x\) and \(x^3+2x+2\) as unaudited leads ([prompt L37-L39](web_ui_prompts/prompt_w17_6p1_6pro_berkovich_z1_law_and_g2_bridge.md#L37-L39)), while the ledger lists them as cross-family certified ([L53](../../STRENGTH_LEDGER.md#L53-L53)). This is an input inconsistency, not a response defect.
20. **Novelty is judged against a later HEAD.** The audited inputs are pinned at `f8a6ce8`, but novelty is judged against later work: Astra `2c91ccb` and `a06a9be`, and Fable `deacc36`. Fable `deacc36` has no collision overlap.

## List B — high-impact load-bearing claims (second-family sign-off)

1. **Bolza \(\alpha_2=11/8\)** for both \(dx/2y\) and \(x\,dx/2y\). Astra `2c91ccb` agrees post-pin, so this audit is the third family.
2. **The Bolza all-degree lattice for \(N\le3m\)**, through the budget-3 generator inequalities.
3. **The collision counterexample:** \(h^1=2\) for every pole order. It closes Carbon `P0-1` negatively.
4. **The subcurve-degree criterion** as the replacement hypothesis for marked pole-window theorems.
5. **The 277.a.277.1 canonical and pointed lattices** at 2 and 277, using regular-model integrality at the nonsplit thickness-one node.
6. **The \([4,5]\) normalization and literal `IsDisc 2` window** at \(\mu=1\) at both primes.
7. **The five additive types:** Tate data, \(\alpha\) values, and the III\* excess \(1/12\) on a curve other than \(E_{8,1}\).
8. **Swan-zero forcing** for IV and IV\* over \(\mathbb Q_2\).
9. **Non-uniqueness of the \(E_6\) maximizer** (a ray of type-2 maxima).
10. **The derivation-module law** (single-witness reduction), which underlies every lattice.
11. **The `IsLogarithmic`/`IsIntegralForm` dictionary** under the stated Laurent embedding.
12. **The regular semistable theorem** (vertical component valuations suffice).
13. **The §2.3 certificate criterion** (orthogonality plus supporting inequalities), as used for every lattice.
14. **The 2-isogeny inertia obstruction** \(3/8\ne1/4\). It is already in the record, re-derived here.

## Receipts

**Custody** ([verifier](../checks/opus_audit_w17_6p1_check.py#L1589-L1610)):

| Input | Bytes | SHA-256 |
|---|---:|---|
| Prompt | 13,205 | `e283f7cd5eb24ea48d976b2a2605555635cce873e85744c0aa4b1d0aa4d921a5` |
| Response | 32,270 | `2e704569f29264224bc3fe6acf6e291cce75ceb7d4a75958fe77152f72ff50e9` |
| `statements_only.tar` (41 Lean members + 1 directory) | 346,624 | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| `STRENGTH_LEDGER.md` at `f8a6ce8` | — | `8372b7a1576b517c37551d2f2f63213db348023d316ebf1f879ee668e6449b54` |

- One byte-identical mirror of the response exists under the private response archive.
- The prompt and the three Astra context files equal their pin blobs.
- HEAD moved from `f8a6ce8` to `deacc36` during the audit. None of the twelve intervening commits changes an audited input or the ledger.

**Verifier runs.** All runs used `uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w17_6p1_check.py` with Python 3.14.6 and SymPy 1.14.0. The checkpoint lived in the agent scratch volume. These runs were made before this report was written.

| Run | Result | Stage time | Wall time |
|---|---|---:|---:|
| Fresh, `--checkpoint` | 12/12 PASS | 1.48 s | 2.76 s |
| `--resume` (11 stages reused, privacy rerun) | 12/12 PASS | 0.03 s | 1.19 s |
| `--selftest` | 32/32 controls | 1.36 s | 2.65 s |

Stage seconds in the fresh run:

| custody | archive | bolza_lo | bolza_up | bolza_lat | types5 | e1e6 | others | g2_277 | collision | gatec | privacy |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.70 | 0.00 | 0.04 | 0.01 | 0.21 | 0.06 | 0.14 | 0.07 | 0.14 | 0.02 | 0.05 | 0.02 |

- Every stage runs under its own 15 s SIGALRM.
- Inputs digest `2e993f5e4527814f`; facts digest `bf768a8377dbe942`.
- The [self-test](../checks/opus_audit_w17_6p1_check.py#L1801-L1889) rejects these mutations:
  - a corrupted response SHA-256 and a corrupted TAR SHA-256;
  - Bolza \(11/8\) changed to \(3/2\) or \(5/4\) on the lower side, to \(5/4\) on the cover side, and to \(3/2\) as the supremum;
  - the \(V\)-weight \(5/2\);
  - a dropped cell \(w(z)=1\);
  - a lattice \(\alpha\) of \(5/4\), and a pole budget of \(4m\);
  - the \(m=3\) entry \(4V\) changed to \(8V\);
  - the missing residue case \(t^2+t+1\);
  - III\* \(\alpha\) values of \(11/12\) and \(13/12\);
  - a Tate type IV claimed as IV\*;
  - the 277 node moved to \((22,102)\), \(c_1=+1\), and an extra canonical generator;
  - the \(E_6\) depth \(10\) and the \(E_1\) weight \(J\to2\);
  - collision \(h^1=0\);
  - the sealed-curve guard, an injected privacy path, and a corrupt checkpoint (which falls back to a fresh run).

**Verifier file.** 90,271 bytes, 1,913 lines, SHA-256 `582880221c00b37ce84313dbba887ea90c512fbdbb7abe5179f4b08e38aafe50`.

**Hygiene.** This audit made no Lean invocation, no commit and no push, and edited no tracked file. Scratch stays outside the repository.
