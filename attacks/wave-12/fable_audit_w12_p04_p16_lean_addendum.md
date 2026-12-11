# Addendum to the W12-P04/P16 audit: four W12-P16 reductions compiled in Lean 4.34.1, and the twelve geometric leaves read against the archive

**Auditor:** Fable 5.2 (max), independent cross-family pure-mathematics auditor (`fable-w12-swarm-c`).
**Supplements:** the committed [audit report](fable_audit_w12_p04_p16_swarm.md), SHA-256 `90f6308a0dda0c346e61a5a8150893cd20408fab1223e7a84683d1aa862deb8c`, and [its verifier](../checks/fable_audit_w12_p04_p16_check.py), SHA-256 `8be661fa2a158ac322a5fe644dcf95b64ba2fe51b061911975df5c85ffd0833f`. Both stay byte-identical. The report says that [no Lean build was run](fable_audit_w12_p04_p16_swarm.md#L6-L6) and that [its ranked targets are proposals with proofs on paper](fable_audit_w12_p04_p16_swarm.md#L229-L231). This addendum supplies the builds for three of those targets and for one reduction that the report books as existing, and it reads the twelve leaves that the report leaves unchecked. One row of the report is corrected (torsion), one verdict is sharpened (`Complete`) and one statement on novelty is qualified (`SplittingProperties` and `PsiFibre`, section 3); all others stand.
**Audited input:** the *W12-P16 response* *(private archive)*, `45,863` B, SHA-256 `ec65b1e1ea84baa0c111843a8e03a56d9b17c29226abe5eaa766fb42db8cdaa2`. W12-P04 is not touched here.
**Head at the last check:** `7f5ff3cf0b8e8aed4f1418116b0a9c2639bf4206`. No `.lean` file in the repository at that head, tracked or untracked, states any of the four reductions of section 2 ([search](#6-verifier-execution-and-receipts)).
**Verifier:** [fable_audit_w12_p16_lean_leaves_check.py](../checks/fable_audit_w12_p16_lean_leaves_check.py), SHA-256 `e35328db68e1609843a1be1128d547512032830e68c8b3f0a9d04685006b0df3` (`67,938` B, `1,215` lines, `71` `require` call sites, `11` mutation controls, no `assert`). Its six fast stages exit `0` in **`0.01 s`**. Its four Lean stages exit `0` in `256.2 s` ([section 6](#6-verifier-execution-and-receipts)).
**Status of the Lean results:** the three sources are embedded verbatim in the verifier and compiled unchanged by `tools/lean_4341_toolkit.py`. Each imports archive modules only. They are audit evidence. They are not repository modules, they have no Gate-B audit, and they add nothing to the module count.

Evidence classes: **compiled** means compiled unchanged in Lean 4.34.1 against the archive with no warning, a clean kernel replay, the axioms `propext`, `Classical.choice` and `Quot.sound` only, no dependency on an archive placeholder, and a positive control in which the archive's own `statement` is seen to depend on `sorryAx`. **exact** means integer arithmetic in the verifier. **read** means compared with the archive text; the verifier binds, by number and text, the lines that the argument turns on. **derived** means a paper argument checked by hand.

---

## 1. What this adds

| Item | Committed report | This addendum |
|---|---|---|
| `LargeImageAbove` gives `SerreUniformity` from degree three (its rank 1) | conclusion of P16 `QUALIFIED`; proof on paper | **compiled**; the restriction to a degree range is proved faithful; the near miss at degree two is a kernel-checked inequality |
| `AbcInequalityFields.Statement` without `SharpInequalityAllDegrees` (rank 2) | `VERIFIED`; proof on paper | **compiled** |
| `EffectiveFaltingsCosets.Statement` without `AckermannBounds` (rank 3) | `VERIFIED`; proof on paper | **compiled** |
| second clause of `TorsionCM` from the first | [booked as existing Lean](fable_audit_w12_p04_p16_swarm.md#L198-L198); the [two theorems it cites](fable_audit_w12_p04_p16_swarm.md#L64-L64) give `CMFieldProperties` and `Statement ↔ Torsion` only | **row corrected**: this part was not in Lean. Now **compiled**; `TorsionConjecture.Statement` becomes one inequality |
| eleven geometric leaves | [not certified](fable_audit_w12_p04_p16_swarm.md#L52-L54) | accepted on a literal reading (**read**); four remarks |
| `Complete` | not certified | `QUALIFIED`: the leaf holds, and two steps of P16's sketch do not meet the text of the archive |
| `StableNeronHeightWith` from `StableHeightWith` and `DegreeIsStable` | [not certified](fable_audit_w12_p04_p16_swarm.md#L50-L50), two missing inputs named | `QUALIFIED`: one further obstacle, the two clauses quantify over different kinds of field |
| ranks 4 to 6 | proposals | unchanged, not compiled |

**No false positive was found.** The four reductions compile. Each of the twelve geometric leaves holds as the archive states it, as far as a reading can tell.

**Lean-ready leaves, ranked.** `LogFormsAreDivisorial` is a repository theorem already and is the reference point. Next to it:

1. **Serre from degree three** (compiled). It cuts a clause that P16 keeps whole.
2. **Torsion: the rational clause from the geometric one** (compiled). A formal obligation since Wave 5, which the Wave 6 formal attempt did not reach.
3. **Faltings cosets** (compiled). Both clauses of `AckermannBounds` go.
4. **abc over number fields** (compiled). `SharpInequalityAllDegrees` goes.
5. **BMY assembly**, rank 4 of the report (not compiled). It combines two repository theorems and needs them as imports.

Items 1 to 4 need a Gate-B audit and a module number before they count. They need no further mathematics. None of the twelve geometric leaves is Lean-ready.

---

## 2. Four reductions, compiled

### 2.1 `TorsionConjecture.Statement` is its geometric clause

```lean
theorem torsionCM_iff (X : ℕ) (A : AbelianVariety K) :
    TorsionCM X A ↔
      {P : GeometricPoint A | IsOfFinOrder P ∧
        ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ X

theorem torsion_statement_iff_geometric :
    TorsionConjecture.Statement ↔
      ∀ (g d : ℕ) (K : Ground) [NumberField K] (A : AbelianVariety K),
        finrank ℚ K ≤ d → A.dimension ≤ g →
          {P : GeometricPoint A | IsOfFinOrder P ∧
            ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ bound g d
```

[`TorsionCM`](../../statements_only/statements_only/TorsionConjecture.lean#L70-L72) has two clauses: a bound for the geometric torsion points fixed by the automorphisms that fix the CM scalars, and the same bound for the torsion points over $K$. *P16 derives the second from the first* *(private archive)*. The Wave 5 audit has the same argument as a derived result, ["Not formalized; it needs the scheme-theoretic injectivity"](../wave-05/fable_remaining_archive_deep_audit.md#L160-L160), and lists it among the [formal obligations](../wave-05/fable_remaining_archive_deep_audit.md#L461-L461). The [Wave 6 formal attempt did not produce it](../wave-06/gateb_lean_audit_w6_11files_astra.md#L129-L129). The repository theorem [`torsion_statement_iff`](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L682-L683) removes `CMFieldProperties` and keeps both clauses.

The Lean proof runs as follows ([source](../checks/fable_audit_w12_p16_lean_leaves_check.py#L315-L424)). Composition with $\operatorname{Spec}\overline{\mathbb Q}\to\operatorname{Spec}K$ sends a point over $K$ to a geometric point. This map is injective: a field extension is faithfully flat, so the morphism of spectra is flat and surjective, hence an epimorphism of schemes (`Flat.epi_of_flat_of_surjective`), and it stays one in the category over $\operatorname{Spec}K$. It preserves finite order, because composition is a homomorphism of monoids on points (`MonObj.comp_pow`). Its image is fixed by `arithmeticAction s` for every `s`, because `s` commutes with `algebraMap K Algebraic`. The hypothesis on the CM scalars is not used. `Set.encard_le_encard_of_injOn` then compares the two cardinalities.

### 2.2 `SerreUniformity` remains for degrees one and two only

```lean
theorem serreUniformity_iff_split :
    SerreUniformityQuestion.SerreUniformity ↔
      SerreUniformityOn (fun d => d ≤ 2) ∧ SerreUniformityOn (fun d => 3 ≤ d)

theorem largeImageAbove_implies_serreUniformityOn_three_le :
    SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → SerreUniformityOn (fun d => 3 ≤ d)

theorem serreUniformity_iff_low_degree (hLarge : SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20)) :
    SerreUniformityQuestion.SerreUniformity ↔ SerreUniformityOn (fun d => d ≤ 2)

theorem serre_threshold_near_miss :
    2 ^ 2 ^ (252500 * 2 ^ 2 + 8) * (2 + Nat.log 2 5) ^ 120 < 2 ^ 2 ^ 2 ^ 20 * 2 ^ 4
```

`SerreUniformityOn P` is the archive clause [`SerreUniformity`](../../statements_only/statements_only/SerreUniformityQuestion.lean#L67-L77) with one hypothesis `P (finrank ℚ F)` inserted ([source](../checks/fable_audit_w12_p16_lean_leaves_check.py#L197-L313)). The verifier compares the two texts, and the first theorem proves that the clause is the conjunction of its two degree ranges, so the restriction loses nothing. For $d\ge3$ one has $2^{20}+4d\le252500\cdot2^d+8$, hence $2^{2^{2^{20}}}d^4\le2^{2^{252500\cdot2^d+8}}$. A prime above the Serre threshold is then above the threshold of [`LargeImageAbove`](../../statements_only/statements_only/SerreUniformityQuestion.lean#L101-L103), and `¬ p ∣ discr F` selects its `Full` branch. At $d=2$ the comparison of exponents fails, since $1048584>1010008$, and the last theorem shows that the thresholds themselves are in the wrong order at discriminant $5$. That is *P16's near miss* *(private archive)* as a kernel-checked statement. P16 then *keeps the whole clause* *(private archive)*. The committed report corrects this on paper as its rank 1.

So under the first conjunct of the [archive statement](../../statements_only/statements_only/SerreUniformityQuestion.lean#L105-L109) the third is equivalent to its restriction to fields of degree one and two.

A note for the module: the kernel does not evaluate `Nat.pow` at exponents of this size, so a comparison of closed towers fails as soon as it reaches a definitional check. `two_pow_tower_lt` proves the comparison with variables in the exponents and is then instantiated.

### 2.3 `AbcInequalityFields.Statement` without its first conjunct

```lean
theorem abcFields_statement_iff :
    AbcInequalityFields.Statement ↔
      AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧
      AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree
```

The [statement](../../statements_only/statements_only/AbcInequalityFields.lean#L82-L85) has three conjuncts. The first, [`SharpInequalityAllDegrees`](../../statements_only/statements_only/AbcInequalityFields.lean#L57-L58), follows from the second, [`SharpInequalityFixedDegree`](../../statements_only/statements_only/AbcInequalityFields.lean#L68-L68). The two differ in the additive constant only: $2^{2^{2^{A}}}$ in the first and $2^{2^{B}}$ in the second, with $A=(d+3)!^{80(d+1)}(n+2)^{d+1}$ and $B=(d+3)!^{160}(n+2)^{2}$. For $d\ge1$ one has $B\le A<2^{A}$, with $B=A$ exactly at $d=1$. At $d=0$ one has $B=A^{2}>A$ and still $B\le2^{A}$ (**exact**). *P16 treats that case separately* *(private archive)* and correctly. In Lean it never arises: [`SharpInequalityAt`](../../statements_only/statements_only/AbcInequalityFields.lean#L45-L47) assumes `finrank ℚ F = d`, and a number field has positive degree.

The repository has the comparison for every $d\ge1$ and every $n$, as [`abcFields_fixedDegree_implies_allDegrees_at_d`](../lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean#L893-L916). What the modules lack is the empty case $d=0$ and the assembly into an equivalence for the statement. A [Gate-B scratch check](../wave-04L/gateb_lean_audit_w4Le_astra.md#L120-L120) derived the implication, with the same remark on degree zero, and stored it in no module. [Source](../checks/fable_audit_w12_p16_lean_leaves_check.py#L91-L195)

### 2.4 `EffectiveFaltingsCosets.Statement` without `AckermannBounds`

```lean
theorem cosetListWith_mono {A A' : ℕ → ℕ} {B B' : ℕ → ℕ → ℕ}
    (hA : ∀ g, A g ≤ A' g) (hB : ∀ g d, B g d ≤ B' g d) :
    CosetListWith A B → CosetListWith A' B'

theorem effectiveFaltingsCosets_statement_iff :
    EffectiveFaltingsCosets.Statement ↔
      EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst ∧
      EffectiveFaltingsCosets.CutOutInWeight
```

[`AckermannBounds`](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L420-L422) has two clauses. Its coset list at row 18 follows from the list at the sixth jump inside [`ExplicitWith`](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L412-L418), by the domination clause at $j=6$ and the monotonicity lemma. [`CosetListWith`](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L248-L260) is monotone in three places: the two size bounds inside `SizedSubgroup`, the degree bound, and the height bound, where `boundaryCount` and $1+\log\lvert\operatorname{disc}F\rvert$ are non-negative. Its off-coset clause at row 17 follows from [`CutOutInWeight`](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L424-L426). That step is a [repository theorem](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L330-L338), whose proof the source repeats. A [Gate-B scratch check](../wave-05/gateb_lean_audit_uncond_r8r9_astra.md#L47-L47) had reached the statement with the row-18 list still kept. *P16 states the reduction* *(private archive)* without the monotonicity argument.

### 2.5 Receipts

| Embedded source | SHA-256 | Size | Imports | Audited by the toolkit | Result |
|---|---|---|---|---|---|
| [torsion](../checks/fable_audit_w12_p16_lean_leaves_check.py#L315-L424) | `99735a2ede3188edde56c195c7dbe45dff961a6227067927c19d58e920b1ce25` | `5,229` B, `109` lines | `TorsionConjecture` | 8 named theorems; 15 stored declarations, 14 of them theorems | **compiled** |
| [Serre](../checks/fable_audit_w12_p16_lean_leaves_check.py#L197-L313) | `1e57b2ca96cbc5da1462b380968aef508b55dcd0c270866598f77d107b4a0c98` | `6,194` B, `116` lines | `SerreUniformityQuestion` | 7 named theorems; 17 stored declarations, 16 of them theorems | **compiled** |
| [abc and cosets](../checks/fable_audit_w12_p16_lean_leaves_check.py#L91-L195) | `2220d1ccecf92b0e33a69feb570df909436b62834d457279bbc3fa5e263794d2` | `5,212` B, `104` lines | `AbcInequalityFields`, `EffectiveFaltingsCosets` | 7 named theorems; 13 stored declarations, 13 of them theorems | **compiled** |

The stored declarations are the named ones and the auxiliary ones that Lean generates for them. Two negative controls go through the same toolkit. With `2 ≤ d` in place of `3 ≤ d` the Serre source does not compile: the first error, `omega could not prove the goal`, is at line 28, inside the threshold lemma. With the proof of `rational_le_geometric` replaced by `sorry` the torsion source compiles with one warning, and the axiom audit reports `sorryAx` for that lemma and for the two theorems that depend on it, and for no other. [Lean stages](../checks/fable_audit_w12_p16_lean_leaves_check.py#L954-L996) · [Controls](../checks/fable_audit_w12_p16_lean_leaves_check.py#L999-L1048) · [Acceptance rule](../checks/fable_audit_w12_p16_lean_leaves_check.py#L888-L900)

---

## 3. The twelve geometric leaves, read against the archive

The committed report sets aside twelve leaves that P16 marks **PROVED** by standard algebraic geometry. I read each sketch against the definitions it unfolds to. All twelve leaves hold as the archive states them. Eleven sketches meet the text. The sketch for `Complete` does not, in two steps, and is repaired by a standard construction (remark 1). P16's own warning that the existential `GlobalModel` *cannot supply the universal clauses* *(private archive)* is correct, and its sketches respect it. Two of the twelve were derived before P16: the [Wave 11 report](../wave-11/fable_w11_smoothcurve_disc_to_forms_and_g0_abc.md#L100-L102) has `PsiFibre`, with the same family, and `SplittingProperties`, and formalizes neither. The committed report calls [the sketches for the other leaves new in P16](fable_audit_w12_p04_p16_swarm.md#L54-L54); for these two that needs this qualification. All twelve remain paper proofs, and none is near Mathlib. For each leaf the table says what the literal text demands and why it holds (**read**), and names the classical input, which is taken from the literature and not proved again here. [Bound lines](../checks/fable_audit_w12_p16_lean_leaves_check.py#L685-L743)

| Leaf | Archive | What the text demands, and why it holds | Classical input |
|---|---|---|---|
| `FiniteBad` | [clause](../../statements_only/statements_only/SharpMordellConjecture.lean#L616-L622), [`HasEtaleReduction`](../../statements_only/statements_only/SharpMordellConjecture.lean#L326-L329), [`SmoothCurve`](../../statements_only/statements_only/SharpMordellConjecture.lean#L251-L256) | For all but finitely many primes, a smooth proper model over the valuation ring with a closed subscheme that is étale over that ring and whose trace on the curve is exactly the marked set. Curves are smooth, proper and geometrically integral by definition. | spreading out; outside a finite set the closures of finitely many closed points are étale over the base and pairwise disjoint |
| `SplittingProperties` | [clause](../../statements_only/statements_only/SharpMordellConjecture.lean#L578-L580), [`Pair.Split`](../../statements_only/statements_only/SharpMordellConjecture.lean#L542-L550), [`Point`](../../statements_only/statements_only/SharpMordellConjecture.lean#L272-L274) | Every split has `n = P.degree`. Points are sections, so a point is determined by its centre and `injective` gives `n` distinct centres. `divisor` is an equality of sets, so every point over `Δ` is rational. Over a number field the residue extensions are separable. A splitting field exists, and the base change is again a curve because geometric integrality is part of the structure. | points of the base change of a finite separable residue field |
| `PsiFibre` | [clause](../../statements_only/statements_only/SharpMordellConjecture.lean#L628-L628), [`IsPsiHeight`](../../statements_only/statements_only/SharpMordellConjecture.lean#L611-L614), [`FiniteModuli`](../../statements_only/statements_only/SharpMordellConjecture.lean#L563-L565) | The clause asks for one witness `w` per pair, within `c` of `h F P`. Take `h` to be a chosen witness and `c = 0`. `FiniteModuli 3` runs over all fields: in positive characteristic the set is empty, because the base is the spectrum of `ℚ`; in characteristic zero at most six isomorphisms carry three points into the three marked ones. | a curve of genus zero with a rational point is the projective line; the bundle of degree one is ample |
| `Complete` | [clause](../../statements_only/statements_only/SharpMordellConjecture.lean#L686-L697), [`NodalFamily`](../../statements_only/statements_only/SharpMordellConjecture.lean#L502-L514), [`IsPresentation`](../../statements_only/statements_only/SharpMordellConjecture.lean#L486-L487), [`HasHeight`](../../statements_only/statements_only/SharpMordellConjecture.lean#L604-L609) | Finitely many families such that every pair becomes a fibre of one of them after a finite extension. Each family has an integral total space and a base that is proper over `ℚ`. The marked point enters through `IsImage` only: it is a point of the total space. The hypothesis `2 < 2 * g + m` is stability of the curve with its divisor. | a finite cover of the stack of stable curves with a divisor of degree $m$ by an irreducible projective scheme that carries a stable family; relative ampleness of $\omega(Z)$; two globally generated bundles on a projective total space |
| `SectionIdentities` | [clause](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L194-L199), [`IsChart`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L135-L137), [`GlobalSections`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L171-L172) | The generator of a chart is unique because the derivation of the chart is not zero: otherwise `IsNodal` would make the chart unramified over the base. The generators of two charts differ by a unit on the overlap, since each generates the relative dualizing sheaf. The range inside `GlobalSections` is a module already, because the square of the model commutes. | the dualizing sheaf of a family of complete intersections is invertible and generated by the Jacobian differential; finiteness of global sections on a proper scheme; flat base change |
| `DegreeIdentities` | [clause](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L201-L209), [`integral` and `wedgeNorm`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L162-L167), [`IsFrame`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L174-L178) | It holds for a frame of rank zero, which occurs in genus zero: the empty wedge has index one, the empty product is one, and the last identity reads $0=0$. In the identity between `integral` and `mass` the two sums run over different sets of points. They differ in finitely many points, which the integral does not see. | the index of a sublattice equals the index of its top wedge over a Dedekind domain; change of variables on a compact Riemann surface; Hadamard's inequality for the infimum over determinant one; the product formula for the independence of the frame |
| `NodeIdentities` | [clause](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L229-L234), [`IsNode`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L213-L216), [`IsThick`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L222-L222) | The base is any Dedekind domain with the given fraction field, and Mathlib counts fields as Dedekind domains. Over a field no point is thick and the clause holds with an empty set of nodes. The generic point of a fibre component is formally smooth and cannot be thick, by dimension. Independence of the uniformizer needs the étale chart shrunk to where the ratio of two uniformizers is a unit. | the étale-local form $xy=\pi^m$ of a node over a discrete valuation ring with smooth generic fibre; finitely many singular fibres |
| `RankEq` | [clause](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L271-L272) | `finrank` over the ring of integers of a finitely generated torsion-free module is its generic rank. With genus at least two and $m\ge2$ the natural-number expression $(2m-1)(g-1)$ has no truncation. The genus is taken before base change, which preserves it. | Riemann–Roch on the generic fibre |
| `FibreIdentities` | [clause](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L274-L278), [`IsModel`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L146-L152), [`IsDualising`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L108-L109) | An equivalence. From nodal geometric fibres one must produce Zariski charts presented by $n+1$ generators and $n$ relations with a nodal Jacobian derivation. From the charts one must produce the étale-local form at every geometric point that is not smooth. A field is allowed as base here too. | a flat morphism with complete-intersection fibres is Zariski-locally a relative global complete intersection; a singular point whose singular scheme is unramified over the base is an ordinary double point |
| `AdditionLawsExist` | [clause](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L311-L316), [`Charts` and `Coordinates`](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L38-L56), [`IsLawOn`](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L293-L297) | `Charts` is a closed embedding in projective space, since the ratios generate each chart ring. So the cone over a closed set is cut out by forms over the ground field. A law must give coordinates of the quotient wherever it does not vanish. That holds for every tuple that is right on a dense open set, because the product of the variety with itself is integral. | completeness of a finite system of laws: on a cover by basic open sets the cleared denominators do not vanish |
| `AllVarietiesOccurInFamilies` | [clause](../../statements_only/statements_only/HeightConjecture.lean#L232-L236), [`TopFormModel` and its norm](../../statements_only/statements_only/HeightConjecture.lean#L17-L35), [`HasGoodReductionAt`](../../statements_only/statements_only/HeightConjecture.lean#L122-L124) | Dimension zero is allowed, and there every model is regular and all forms are proportional. The ring of a model is only birational to the variety, and the norm does not see the difference. The scalar in the equivalence cannot be zero, since the form of a model is not zero. Good reduction is defined as trivial inertia on the torsion prime to the residue characteristic. | an abelian scheme over an open part of the base; a meromorphic top form of finite $L^2$ norm on a complex torus is holomorphic |
| `DegreeIsStable` | [clause](../../statements_only/statements_only/HeightConjecture.lean#L284-L289), [`smoothMultipliers`](../../statements_only/statements_only/HeightConjecture.lean#L157-L162), [`stableHeight`](../../statements_only/statements_only/HeightConjecture.lean#L279-L282) | The second variety is only assumed to have the composite function field. So it is the base change up to a translation, which changes neither the Néron model nor the lattice. `smoothMultipliers` runs over every essentially smooth valuation ring of the function field, not over one model. With the two inputs it gives the Néron lattice, `bounds` is a closed half-line and `stableHeight` is its end. | rational maps into an abelian variety extend; the Néron property; a semiabelian model is the identity component of the Néron model, and that component is stable under base change |

Six remarks go beyond P16's text.

1. **`Complete`: two steps of the sketch do not meet the text.** P16 *takes the pieces of a finite affine cover of its moduli scheme as the list of families* *(private archive)*. A member of the list is a `NodalFamily`, whose base is proper over `ℚ` (`properBase`). An affine open piece of positive dimension is not proper. P16 also *reads `s` and `r` as generators and relations* *(private archive)*. In `IsPresentation` both are frames: `s` generates a line bundle $M$ and `r` generates $M\otimes L^{-k}$, where $L=\omega(Z)$ is the bundle with local generator `log`. One construction repairs both. Take one family over an irreducible projective cover of the stack, with $H$ ample on the base. For suitable $N$ and $k$ the bundles $M=(L\otimes\pi^*H^{N})^{k}$ and $M\otimes L^{-k}=\pi^*H^{Nk}$ are globally generated. The total space is integral, because it is flat over an integral base with reduced fibres and an integral generic fibre (**derived**).
2. **`Complete`: stability concerns the divisor alone.** P16 takes the stack of curves *"with one distinguished point and an unordered degree-$m$ étale divisor"* *(private archive)*. If the point counted for stability, $\omega(Z)$ would have degree zero on a rational tail through the point and one point of the divisor, and would not be ample. The sketch is right when the distinguished point is read as a point of the universal curve. A finite cover by a scheme exists for every separated Deligne–Mumford stack of finite type; a level structure is not needed.
3. **`PsiFibre` needs less than P16 proves.** The step that *all witnesses differ by a bounded amount* *(private archive)* is not needed, because the clause asks for one witness. The wiki catalog already records that the clause asks for existence.
4. **Empty frames and fields as bases.** `DegreeIdentities` quantifies over all models, also in genus zero, where every frame is empty. `NodeIdentities` and `FibreIdentities` allow a Dedekind domain that is a field. P16 argues with a non-empty frame and over a discrete valuation ring. The clauses hold in the other cases too.
5. **`AllVarietiesOccurInFamilies` uses the easy half of the criterion, and no semistable reduction.** P16 *cites Néron–Ogg–Shafarevich* *(private archive)*. The archive defines good reduction by the Galois action, so only "good reduction implies unramified torsion" is used. The Wave 14 audit [names semistable reduction and the Hodge ideal for both height leaves](../wave-14/opus_audit_w14_p09_p16_swarm.md#L152-L152). By the text this leaf needs neither: it speaks of archimedean norms and of the Galois action only.
6. **`DegreeIsStable` rests on all smooth places.** P16 speaks of *the multiplier ideal of a regular top form* *(private archive)*. The archive's `stableHeight` is defined through every essentially smooth valuation ring of the function field. The two agree, by the extension of rational maps and the Néron property.

---

## 4. `StableNeronHeightWith`: the two clauses speak of different fields

P16 derives [`StableNeronHeightWith`](../../statements_only/statements_only/HeightConjecture.lean#L225-L230) from `StableHeightWith` and [`DegreeIsStable`](../../statements_only/statements_only/HeightConjecture.lean#L284-L289) and writes *"apply `DegreeIsStable` directly"* *(private archive)*. The clause to be derived quantifies over an abstract number field: `∀ (L' : Type) [Field L'] [NumberField L']`, with a ring map from `L₁`. `DegreeIsStable` is stated for `K L : IntermediateField ℚ (AlgebraicClosure ℚ)`. So it does not apply to the target as it stands (**read**).

One must choose an embedding of `L'` in `AlgebraicClosure ℚ` and transport along the isomorphism of `L'` with its image: the abelian variety, the algebra structure on its function field, the smooth model over the ring of integers with its Néron property, the compositum condition, and the set of multipliers together with the differential form it is computed from. Nothing is lost mathematically, because each of these notions is invariant under an isomorphism of fields (**derived**). In Lean each transport is a proof obligation of its own, and all of them come before the two inputs that the committed report names, semistable reduction and Néron models.

The second branch of P16's argument is correct and is not immediate either. A smooth proper model of an abelian variety is an abelian scheme: the torsion is unramified by smooth proper base change, so an abelian scheme exists; the model maps to it by the Néron property; and the map is an isomorphism by purity of the exceptional locus, since the special fibre is irreducible and maps onto the special fibre of the abelian scheme. The model is then the Néron model, and the first branch covers it (**derived**).

Verdict: the reduction stands as a paper argument, as the committed report has it. It is not a Lean-ready target.

---

## 5. Not done

- **Ranks 4 to 6 of the committed report are not compiled.** Rank 4 combines two repository theorems and would import their modules; the route used here compiles against the archive only. Rank 5 is a transport of the same kind as in section 4. Rank 6 removes no clause.
- **`Logarithmic.General → Special`.** P16 marks it **PROVED** in its *roster* *(private archive)* and its *ledger* *(private archive)* and gives no argument for it anywhere in the response. The implication is on record as a [derived result of Wave 2](../wave-02/webui_audit_w2_05_08_carbon.md#L151-L151), and no Lean theorem states it. It is not an instance of the general clause: the [special clause](../../statements_only/statements_only/BombieriLangHeights.lean#L359-L363) asks for a site. For the projective analogue the wiki page on hyperbolicity has the descent as an inferred argument and names the control of sizes through the iteration as a substantive input; P16 keeps the projective `Special` as a generator and drops the logarithmic one. It was not checked here.
- **`BombieriLangWith → BombieriLang`**, `Szpiro → Count` and the regulator clause were not looked at again. The committed report's verdicts stand.
- **No module, no Gate-B audit.** The module count of the wiki does not change.

---

## 6. Verifier execution and receipts

```
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w12_p16_lean_leaves_check.py
PASS: fable_audit_w12_p16_lean_leaves_check.py | stage=fast | sha256=e35328db68e16098 | results=efb6750f69268325 | runtime=0.01s | maxRSS=29.5MB

SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w12_p16_lean_leaves_check.py --stage all --checkpoint CKPT.json --resume
PASS: fable_audit_w12_p16_lean_leaves_check.py | stage=all | sha256=e35328db68e16098 | results=98730d9bb17f1dee | runtime=256.30s | maxRSS=30.4MB
```

| Stage | Time | Covers |
|---|---:|---|
| [`custody`](../checks/fable_audit_w12_p16_lean_leaves_check.py#L516-L603) | `0.015 s` | size, digest and 22 anchors of the P16 response; eight archive files; ten lines of earlier reports and modules; the digests of the supplemented report and verifier |
| [`archive`](../checks/fable_audit_w12_p16_lean_leaves_check.py#L610-L678) | `0.003 s` | 36 archive lines behind the four reductions; the Ackermann rows 17 and 18 |
| [`leaves`](../checks/fable_audit_w12_p16_lean_leaves_check.py#L685-L779) | `0.002 s` | 43 archive lines behind sections 3 and 5; the two field quantifiers of section 4; the proper base of a family in `Complete` |
| [`sources`](../checks/fable_audit_w12_p16_lean_leaves_check.py#L790-L828) | `0.002 s` | digests, imports, 22 theorem heads and 8 headline statements of the three sources; no placeholder token; `SerreUniformityOn` against the archive text |
| [`arith`](../checks/fable_audit_w12_p16_lean_leaves_check.py#L835-L877) | `0.016 s` | the abc exponents for $d\le6$ and $n\le6$; the Serre comparison for $3\le d<200$ and its failure below three; the near miss $2^{1010008}+240<2^{1048576}+4$ |
| [`acceptance`](../checks/fable_audit_w12_p16_lean_leaves_check.py#L884-L938) | `0.000 s` | the rule that reads a toolkit record: one clean record accepted, seven defective ones rejected |
| `lean_cosets_abc` | `63.7 s` | compile, kernel replay and axiom audit of the abc and cosets source |
| `lean_serre` | `52.9 s` | the same for the Serre source |
| `lean_torsion` | `63.4 s` | the same for the torsion source |
| [`lean_controls`](../checks/fable_audit_w12_p16_lean_leaves_check.py#L999-L1048) | `76.2 s` | the two negative controls |
| **total** | **`256.3 s`** | result digest `98730d9bb17f1dee960f4bd0a7d98e4ff3a3ecda5eb89764fe9e7a9d00942aef` |

The fast stages use the standard library only. Each runs under `signal.alarm(15)`. A Lean stage calls the toolkit once or twice in a `tempfile.TemporaryDirectory()` and has a longer limit. With `--checkpoint` every finished stage is saved at once, so an interrupted Lean run resumes at the first unfinished stage; a second run with `--resume` reuses all ten stages and returns the same result digest. The Lean times depend on the load of the host: this run took `256.3 s`, and three earlier runs of the same three sources, under earlier versions of this verifier, took `136.4 s`, `139.7 s` and `269.8 s`.

`--selftest` (`0.12 s` wall) prints `CHECKPOINT_RESUME_ROUNDTRIP_OK` and `MUTATION_CONTROLS_OK 11/11`. The mutations: a changed hypothesis in an embedded source; an inserted `sorry`; an import outside the archive; archive anchors shifted by one line; row 17 for row 18; `DegreeIsStable` read as a clause on abstract fields; a family of `Complete` over an affine base; degree zero admitted in the abc comparison; degree two admitted in the Serre comparison; the constant $262144$ for $252500$; a toolkit record with `sorryAx`.

**Search behind "not in Lean".** At the head named above, every `.lean` file that Git tracks or reports as untracked, 144 of them outside the archive, was searched for `TorsionCM`, `SerreUniformityOn`, `CosetListWith`, `SharpInequalityAllDegrees` and the names of the theorems of section 2. Outside the archive, `CosetListWith` and `SerreUniformityOn` occur in no file. Two modules import `TorsionConjecture`; they hold `torsion_cmFieldProperties`, `torsion_statement_iff` and three closure lemmas for `IsCM`. The only theorem on the Serre clauses is [`serre_largeImageAbove_implies_strongUniformity`](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1160-L1179). The abc comparison occurs once, under the hypothesis `1 ≤ d`. The paper record is the [Wave 5 list of what Lean lacks](../wave-05/fable_remaining_archive_deep_audit.md#L438-L438) and the committed report.

---

## 7. Limits

1. **Compiled, not audited.** The toolkit result is a compile, a kernel replay and an axiom audit on one machine. No second model family has reviewed the statements against the archive, and no vacuity attack was run beyond the two negative controls. `SerreUniformityOn` is a definition of this audit; its faithfulness rests on `serreUniformity_iff_split`. The integrity protocol asks every blueprint that introduces a predicate for a non-vacuity witness and a falsifiability witness. A module would therefore either state the two halves with the hypothesis written out, so that no new predicate remains, or owe those two witnesses.
2. **Section 3 is a reading.** It checks each sketch against the literal predicate and names the classical inputs. It proves none of them, and a reading can miss a trap. The twelve leaves stay paper results.
3. **Scope.** W12-P04 and the graph bookkeeping of W12-P16 are not touched. For them the committed report and its verifier are the record.
