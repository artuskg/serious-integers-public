# Module 92 · Finite-place logarithmic obstructions and elliptic divisor heights

Lean 4.34.1 kernel-verified the two plane obstructions at every rational prime, the SI-10 unit witness at every finite rational place, and both uniform elliptic inequalities on the archive’s `MilnorWood.DivisorHeightLe`. For every rational affine point $q=(a,b)$ of $y^2=x^3-2x$, let $I_q$ be the kernel of evaluation on the Catalan coordinate ring and put $w_q=h(a^2/2)/4$. The public theorem gives

$$
\bigl(\forall h,\ \mathrm{DivisorHeightLe}(1,I_q,h)\Rightarrow
w_q\le h+\tfrac14\log 78339\bigr)
\quad\land\quad
\mathrm{DivisorHeightLe}(1,I_q,w_q+\log 2).
$$

The point-indexed corollary quantifies over Mathlib’s rational Weierstrass point type and excludes precisely its point at infinity. Scheme-level transport to `SmoothCurve.Pair.DiscLe` is open. [Coordinate theorem](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1598) · [Point-indexed theorem](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1606) · [Native disc and height definitions](../../statements_only/statements_only/SharpMordellConjecture.lean#L178)

## Proofs and quantifiers

| Result | Deciding calculation |
|---|---|
| Ordinary triangle inequality | On $K=\operatorname{Frac}(\mathbb Q[s,t])$ both $A=(d\log s)^{\otimes2}$ and $B=(d\log t)^{\otimes2}$ pass with coefficient one. Euler contraction gives $\det M(\lambda(A+B))=\lambda^2$. The iterated coefficient Gauss valuation extends the $p$-adic absolute value and its valuation ring equals the embedded localization $\mathbb Z[s,t]_{(p)}$. Thus $p(A+B)$ fails. Homogeneity and the triangle inequality force $N(p(A+B))\le 2/p\le1$, including $p=2$. The proof assumes neither positivity of $N$ nor an ultrametric triangle inequality. [Seminorm](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L94) · [Localization](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L198) · [Determinant](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L453) |
| Rank-one square | $D=\partial_t-s\partial_s$ kills $ds+s\,dt$. On $\mathbb Q[t][s]$, the coefficient of $s^i$ maps to $g_i'-ig_i$. Coprime numerator and denominator of an invariant fraction are eigenpolynomials with the same eigenvalue. The coefficient equations force the same single power of $s$ and rational coefficients. Hence $\ker D=\mathbb Q$. Contracting a proposed scalar logarithmic square with $D$ in both slots then forces its primitive to be rational. The square is nonzero, its Euler matrix has rank one, and it fails the native test at every $p$. [Constants](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L349) · [Square and exclusion](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L400) · [Matrix rank](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L457) |
| SI-10 | In the projective line’s own function field, $t=1/z$ and $u=(z-d)/(z-e)=(1-dt)/(1-et)$. Its $m$-fold logarithmic differential has scalar $((e-d)/((1-dt)(1-et)))^m$ in the $dt$ frame. Its expansion has order zero and coefficient $(e-d)^m$ when $d\ne e$. The field tensor and the Laurent derivative use the same $u$. For $a+b=c$ and coprime $a,b$, choose $(d,e)=(c,0)$ if $p\nmid c$ and $(a,0)$ otherwise. This selects from the three specified functions before any extending valuation ring is tested. [Functions](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L492) · [Tensor](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L516) · [Laurent identity](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L681) |
| Archive admissibility | `IsSection` gives regularity off the centres $0,a,c$, the stalk value at infinity and its nonvanishing. The ring for `IsIntegralForm` is literally `regularOff (expansion ℚ)`, proved equal to the polynomial line ring. The coefficient has absolute value one at $p$ and valuation one in every valuation subring of every field extension satisfying the archive’s restriction on rational constants. No rank bound enters. The theorem also admits $m=0$ and only requires $a,c\ne0$. [Sections](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L537) · [Ring identification](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L662) · [SI-10](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L702) |
| Arbitrary local discs | Simultaneously evaluating each native finitely supported sum in the embedding and at the marked point gives the same pair of coefficient polynomials. Distinct even and odd pole orders force the order-two and order-three sums to be $U=r^2x+\beta$ and $V=-r^3y+\sigma U+\tau$. Thus $|r^2a+\beta|\le1$ uses the very same $\beta$ as the new equation. The invariant identities are $b_2=-12\beta$, $c_4=96r^4$ and $\Delta=512r^{12}$. [Pole elimination](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1374) · [Invariants](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L754) |
| Coefficients | Taking normalized Laurent coefficients in degrees $1,2,3,4,6$ gives bounds $5,19,67,164,391$ for $a_1,a_2,a_3,a_4,a_6$. It gives $101,663,26113$ for $b_2,b_4,c_4$. The finite-place argument proves integrality of $b_2$ and $\Delta$ in the tested subring. Lean checks $(26113/96)2^5 3^2=78339<17^4$. [Integral recurrence](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L841) · [Convolution bounds](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L889) · [Arithmetic](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L932) |

### The two global height bounds

Write $a^2/2=N/D$ in lowest terms with $D>0$, and $M=\max(|N|,D)$. Then $4w_q=\log M$. For the lower bound the proof opens the actual height witness, including its auxiliary number field, rational algebra structure, point maps, embeddings and independently chosen local radii. For $G=288/D$ it proves $|r^4G|_v\le1$ at finite places and $|r^4G|_v\le78339/M$ at infinite places. The finite step uses the Bézout relation for $N,D$. The global sum uses the given finite support of the radius deviations and the product formula for the single rational element $G$ in the supplied field. [Finite places](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1442) · [Infinite places](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1493) · [Summation](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1542)

For the upper bound, one auxiliary number field contains $u^4=D$ and $v^4=M$. The finite radii are $u$ and the infinite radii are $u/(2v)$. The Catalan windows at orders $2,3,4$ give normalized Laurent witnesses and bounded marked values from $x,-y,x^2-2$. The quotient by the marked ideal has degree one. The product formula for $u$ gives normalized budget $\log M/4+\log2$ exactly. This root construction also covers $a=0$. [Quotient](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L746) · [Local witnesses](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1029) · [Budget](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1092) · [Upper bound](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1112)

## Kernel verification

Lean reported release 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`. The pinned Mathlib source revision was `d13f23b723b8a846827a245b89c10fc7d3f11612`. All 41 regular TAR members, totaling 314,896 source bytes, matched their extracted files and Git blobs at `987c4bd20ac1a965834d77cefebaccc7e4a06795`. The SI-10 source also matched its blob at `0e1c0848cf951a720f6367bbfaeba7b7108abdc0`. Direct imports were `SharpMordellConjecture`, the Wave 16 Lane A module and the Wave 10 Catalan module. The stored objects for the local dependencies were reused. [Archive](../../statements_only/statements_only/SharpMordellConjecture.lean) · *Turn 2* *(private archive)* · [SI-10 source](opus_w16_hasunitmass_polarforms_disc_duality.md#L89) · *Toolkit* *(private archive)*

| Final phase | Wall seconds | Outcome |
|---|---:|---|
| Toolkit compilation | 36.631 | Exit 0, zero warnings and errors |
| Named-object kernel replay | 6.172 | Exit 0 |
| Stored-declaration audit and three explicit type checks | 8.862 | Exit 0, 269 declarations, 224 theorem constants |
| Separate consumer, warnings as errors | 27.253 | Exit 0, 39 examples, covering all 31 public theorems |
| Separate transitive scan | 32.269 | Exit 0, 81,767 distinct constants, four positive controls |

The toolkit ran unchanged. Its complete console output follows.

```text
Ensuring precompiled unmodified statements_only .oleans: ['SharpMordellConjecture']
COMPILED CLEANLY (exit 0, 0 warnings, 36.63s). Auditing axioms...
KERNEL REPLAY: Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc, exit=0 (6.17s)
AXIOM AUDIT: 224 theorems, exit=0, nonstandard=0, tag=[lean-direct] (8.86s)
Stored declarations: 269, placeholder dependencies: 0, positive controls checked: 4
```

The complete `leanchecker -v` output was

```text
replaying Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc
```

The stored-declaration axiom union was `propext`, `Classical.choice`, `Quot.sound`. The audits found zero custom axioms, zero occurrences of `sorryAx` in the module’s dependency closure, and zero dependencies ending in lowercase `.statement`. All four admitted archive controls triggered independently. The toolkit’s control and summary lines and the separate closure scan returned

```text
positive control 'AbcInequalityRationals.statement': #[propext, sorryAx, Classical.choice, Quot.sound]
positive control 'BombieriLangHeights.statement': #[propext, sorryAx, Classical.choice, Quot.sound]
positive control 'HeightConjecture.statement': #[propext, sorryAx, Classical.choice, Quot.sound]
positive control 'SharpMordellConjecture.statement': #[propext, sorryAx, Classical.choice, Quot.sound]
STORED_DECL_AUDIT {"failed_controls":[],"placeholder_deps":[],"positive_controls_checked":4,"stored_decls_audited":269,"theorems_audited":224,"violations":[]}
269 roots, 81767 transitive constants, 0 statement suffixes, 0 sorryAx, 4 positive controls
```

The consumer checks the nonzero determinant for $p$ times the sum, the excluded element $1/p$ in the Gauss ring, triple primitivity, existence of extending valuation rings, the prime $2$ in the SI-10 triple $(1,1,2)$, and feasibility at $(0,0)$. It also instantiates the lower bound at $(9/4,-21/8)$ and checks the exact heights $\log 2/4, \log81/4, \log57122/4$ for the three benchmark abscissae. [Consumer](Wave16_M92_Consumer.lean)

### Reproduction

With the toolkit’s pinned cache and its imported local objects available, the author command from the repository root was the following. `BUILD` designates a scratch output directory. The toolkit selected the cached exact archive source by hash.

```sh
M=Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc
E=Wave16.M92.Elliptic
P=Wave16.M92.Plane
L=Wave16.M92.Line
MW=SharpMordellConjecture.Arithmetic.MilnorWood
python3 -B tools/lean_4341_toolkit.py compile "attacks/lean_direct/$M.lean" \
  --out-dir "$BUILD" --timeout 360 \
  --expect-theorem "$E.two_sided : ∀ (a b : ℚ) (e : b^2=a^3-2*a), (∀ h, $MW.DivisorHeightLe 1 ($E.ideal a b e) h → Height.logHeight₁ (a^2/2)/4 ≤ h+(1/4)*Real.log 78339) ∧ $MW.DivisorHeightLe 1 ($E.ideal a b e) (Height.logHeight₁ (a^2/2)/4+Real.log 2)" \
  --expect-theorem "$P.gauss_localization : ∀ (p : ℕ) [Fact p.Prime], ($P.gauss p).valuationSubring.toSubring = $P.primeLocal p" \
  --expect-theorem "$L.regularOff_eq : $MW.regularOff $L.j = RemainingDiscForms.lineRing ℚ"
```

The consumer and second scan used the resulting object directory first in `LEAN_PATH`, followed by the toolkit’s archive/local library and pinned packages. Both ran with `lean -j2 -DwarningAsError=true`. For a source rebuild of the local import closure the toolkit also supports `verify-all attacks/lean_direct --include-untracked --files "$M.lean" --out-dir "$BUILD" --timeout 360`. *Import-order verification* *(private archive)*

<details>
<summary>Independent closure scan source</summary>

```lean
import Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc
import Lean

set_option maxHeartbeats 8000000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let some idx := env.getModuleIdx? `Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc | throwError "module missing"
  let walk := fun (roots : Array Name) => do
    let mut pending := roots
    let mut seen : Std.HashSet Name := {}
    while let some n := pending.back? do
      pending := pending.pop
      unless seen.contains n do
        let some info := env.checked.get.find? n | throwError "unknown dependency {n}"
        seen := seen.insert n
        pending := pending ++ info.getUsedConstantsAsSet.toArray
    return seen
  let roots := env.header.moduleData[idx.toNat]!.constNames
  let seen ← walk roots
  let hits := seen.toArray.filter fun n => match n with
    | .str _ "statement" => true
    | _ => false
  unless hits.isEmpty && !seen.contains `sorryAx do throwError "unexpected term {hits}"
  let controls := #[`SharpMordellConjecture.statement, `BombieriLangHeights.statement,
    `HeightConjecture.statement, `AbcInequalityRationals.statement]
  for n in controls do
    unless (← walk #[n]).contains `sorryAx do throwError "missing positive control {n}"
  logInfo m!"{roots.size} roots, {seen.size} transitive constants, {hits.size} statement suffixes, 0 sorryAx, {controls.size} positive controls"
```

</details>

### Input and product hashes

| Bytes | SHA-256 | Input or product |
|---:|---|---|
| 87,253 | `b797ea98199d7e2950c1e66a5c0c7d85599967bab9a902e46d74aa29280405dd` | Module 92 source |
| 12,047 | `ea90f68c6710210e63c626306a5912383664a5326e9289d00573872d54bdf4b2` | Consumer source |
| 6,991,952 | `5477261182d35f44fc2f0c794976958f9ee339964d9b2d8504b3f2fc84945936` | Kernel-replayed object |
| 71 | `1cfc766497a3f635fb0e14b277108c8f23f00056bf08856c838272aa811bac38` | Full replay transcript |
| 35,205 | `9b73674cc6e37dd3e4eadfe5c0b4c3bc32b00492c6295f6dc352370373587c1d` | Full stored-declaration audit transcript |
| 4,223 | `6c17d27d3fc8f022d41de996a12e5a952c0d0138f2a1d7de6beeed0ba76c309c` | Toolkit-generated audit with three exact type checks |
| 1,435 | `83f8d2f402aa6b622704bbfc9cfb444bbfced243ed0411d5a55621a7339a1e89` | Independent transitive-scan driver |
| 44,486 | `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9` | Unmodified toolkit |
| 28,480 | `20a0041c72379eb691eb279f48994a23437790f644ccc9a5c1da87bc1712e0c0` | W15R-6P3 Turn 2 source |
| 39,779 | `84af31b1c1d038b71446b596f13d73062ccc8bb5daa19d66ed1bdf972a222740` | SI-10 source at the specified commit |
| 346,624 | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` | Original TAR |
| 38,340 | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` | Direct archive source |
| 43,969 | `0c5579ac0c6a708df2a74db822306e4a480d13ec12f21455941df4739f2e2163` | Module 91 source |
| 2,640,736 | `3bed0a5ee857c5bac08ebd2f20c0919f4921f1201cf64bf3eb3952d6549fc12a` | Reused Module 91 object |
| 74,012 | `7fbd98b62148dfba6c2750877f81b219e4bc009f954faa88bac9ebde4b655eb1` | Wave 10 Catalan source |
| 7,283,088 | `e2527b7adf40c0705d96d4ff24e7700e68853747b8c7c15edd592e8158abf3f2` | Wave 10 Catalan object |

## List A — Technical uncertainties and scope

1. The elliptic archive algebra is the actual Catalan Laurent image of $\mathbb Q[x,y]/(y^2-x^3+2x)$, with $I_q=\ker(\mathrm{ev}_q)$. To pass to $P_q=(E,q,\{O\})$ at scheme level, construct the native smooth proper genus-one curve and pair, transport by translation, identify `regularOff j` and every `P.IsIdeal j I` for all `IsExpansion P.x j`, and transport the order and leading-coefficient scaling and marked evaluations. The rational-function-generator branch of `Pair.DiscLe` needs the elliptic nonrationality argument. The archive’s `WeilOfDiscs` and `DiscsOfWeil` quantify over all admissible genera and marking degrees and, through `ForHeights`, all pointed families, ample presentations and `HasHeight` witnesses. [Curve and ideal](../../statements_only/statements_only/SharpMordellConjecture.lean#L346) · [Pair and family quantifiers](../../statements_only/statements_only/SharpMordellConjecture.lean#L638)
2. SI-10 proves attainment of a unit by an explicit admissible form at every prime. An upper bound on the leading coefficient of every other admissible form is a separate step toward the supremum $M_p(m)=0$. The archimedean mass comparison also remains outside this result. [Finite-place source claim](opus_w16_hasunitmass_polarforms_disc_duality.md#L89)
3. This is author kernel verification and a separate importing consumer. Independent cross-family specification review remains open.

## List B — Load-bearing claims for independent review

1. The two-variable coefficient Gauss valuation has the claimed localization as its actual subring of $K$. The homogeneous obstruction includes $p=2$ at equality in $2/p\le1$.
2. On all rational fractions, $D(u)=0$ forces $u\in\mathbb Q$. Both the literal logarithmic-square exclusion and rank one refer to the same nonzero tensor.
3. The same explicit $u$ yields the scheme tensor, its Laurent derivative and the section at infinity. Choosing the pair before the valuation-ring quantifier covers higher rank.
4. Under an arbitrary native embedding the marked evaluation and the leading coefficients come from the same finite sums. This ties $\beta$ in the marked bound to $b_2=-12\beta$ and underlies the bound $78339$.
5. The lower bound sums within the witness field and accounts for the declared finite support. The Catalan upper witnesses fit one number field with the exact product-formula budget for every rational point other than infinity.

## Wiki submission and file checks

The repository CLI accepts the draft as a positional file argument and requires agent and topic slugs. The command was `python3 -B wiki/tools/submit_inbox.py --agent astra-w16-m92 --topic seminorm-si10-elliptic-divisor-height "$DRAFT"`. Submission and scratch draft were byte-identical. The submitted entry contains 3,292 bytes, SHA-256 `d1283391e1561e3f1c4bf7f8c42a5c1d407b67e1871a06385244b2e136a7c25c`. *Wiki entry* *(private archive)*

The first validation reported an active curator lock. After its release, `uv run --offline --with sympy python3 -B wiki/tools/validate_wiki.py --math` exited 0 in 16.814 s.

```text
OK: 13 attack checks (including Wave 5), arithmetic framework and B13 SymPy certificate passed
OK: 25 pages, 41 Lean inventory rows, 0 broken internal links, 157 valid ledger/archive pairs, 2 pending, curator lock absent
```

The requested four-file privacy scan found zero matches (grep exit 1). The module and consumer also passed a source scan for admissions, custom axiom declarations and lowercase archive proof references.
