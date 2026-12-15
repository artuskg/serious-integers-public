# Wall 3 A2 Conditional Finiteness (5) Blind 3rd-Family Audit (Fable, Contract v1.1)

**Layer-1 Mechanical Archive (Neon, operational-only per `private-archive` v1.1 §4).**
**Target:** `attacks/wave-23/astra63_w23_w3_projected_counting_p_and_price5.md:103-140` (commit `dbe049184ae65bba154d89a987037a39dc89d2b8`, SHA-256 `17354759019deaee00e4f64a2bb6e3f377d3630a53c0820036723d4e588bde53`), claims `(D)`, `(C)`, and finiteness of tuples failing `CP-W3-036.md:97-104` `(5)` at `C_g = g`.
**Referee lineage:** Fresh isolated 3rd-family blind referee (`Fable`, read-only, `SI_BLIND_WORKER=1`, `$0` Bedrock).
**Scientific disposition (`Layer 2`):** `PENDING` (awaiting eligible non-author-lineage scientist sign-off; Neon adds zero generalized barriers or interpretation).

---

## 1. LOAD-BEARING PROVED

- **Quoted literal verdicts & strongest supported claims (Section 1 verbatim):**
  - `(D), TARGET:113–137`: `GAP_OR_UNVERIFIED_INPUT` — "Granting UV:284–298 literally and inputs U1–U2, every marked principal Z(B) over its marked field M satisfies 8h_st(B) <= h_lambda + O_g(1), h_lambda <= a*s + O_g(f^{1/4}(1+delta)), and h_lambda <= a(s+delta) + O_{g,R}(1) for f <= R, with non-effective constants." `[implication | verified_3fam_conditional | universal]` · `exec: false`
  - `(C), TARGET:105–109, 139`: `GAP_OR_UNVERIFIED_INPUT, inherited from (D) only` — "Given (D), a record failing (C) has f < (c_g/2beta)^4 and then beta(s+delta) < c_{g,R}, so finitely many records (M, s, H(B)) fail, CM included; this step is fully checked." `[implication | verified_3fam | universal]` · `exec: false`
  - `Finiteness of tuples failing (5) at C_g = g, TARGET:109, 139`: `GAP_OR_UNVERIFIED_INPUT, inherited from (C) only` — "Given (C), a tuple failing (5) lies on an exceptional record, which bounds d, D and S_k and leaves finitely many (D, d, M, S_k(B), H(B)) per g; this step is fully checked." `[implication | verified_3fam | universal]` · `exec: false`
  - Blind countermodel search: `NO_COUNTEREXAMPLE_FOUND` (zero verification credit).
- **Referee-executed controls (`Section 4`, `EXECUTED`, `exec: true`):** Target §1.6 finite block (`TARGET:163-194`) exited `0` reproducing printed values; `f^v Xi f = diag(lambda, lambda)` on 3 four-square choices; 1,500 random symmetric curvature pairs (`<= -2/a` holomorphic sectional, `<= 0` bisectional); 200,000 random `(D) => (C)` parameter draws (`0` violations). No `UNEXECUTED_WITNESS`.
- **Gate C / Gate D delta:** `+0/6, +0/41` each.

## 2. CONDITIONAL / PARTIAL / NUMERIC

- **Literal gaps & `UNVERIFIED_EXTERNAL_INPUT`s (Section 2 quoted):**
  - `U1 — UNVERIFIED_EXTERNAL_INPUT` (`TARGET:130–135` vs `UV:56–58, 79–81, 148–149, 263–271, 286–288`): un-staged Lean 4.34.1 Mathlib meanings (`Ideal.ramificationIdx`, `NumberField.discr`, `topologicalKrullDim`, `Smooth`, `IsProper`, module pullback, sheafified tensor).
  - `U2 — UNVERIFIED_EXTERNAL_INPUT` (`TARGET:124, 126, 128`): un-staged Faltings–Chai IV–V, Baily–Borel, Igusa toroidal/Satake/theta package.
  - `G1 — minor gap` (`TARGET:132`): polarization extension on special fibre.
  - `G2 — minor gap` (`TARGET:137`): properness of `X \ D_X` over stratum and top-down bounded-`f` tree construction.
  - `G3 — presentation` (`TARGET:105 vs 111`) and `G4 — tacit hypotheses` (`TARGET:139`, no defect).
- **Antecedent scope:** Conditional on `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality` (`UnboundedVojta.lean:284-298`); UV consistency not evaluated.

## 3. HUNCHES & UNEXPLORED BRIDGES

None (blind referee return).

## 4. FAILED / REFUTED / NEGATIVE REGISTER

No `FALSE_STATEMENT` or `BROKEN_PROOF` found. No material counterexample found.

### Frozen Verbatim 4-Section Return (Fable, Blind 3rd-Family)

```markdown
## 1. Scoped verdicts

I found no error in TARGET_W3_P_PRICE5.md:103–140. The three verdicts are GAP_OR_UNVERIFIED_INPUT only because two groups of inputs behind (D) are not in the staged files (U1, U2 below).

| Claim | Verdict | Strongest claim still supported |
|---|---|---|
| (D), TARGET:113–137 | GAP_OR_UNVERIFIED_INPUT | Granting UV:284–298 literally and inputs U1–U2, every marked principal Z(B) over its marked field M satisfies 8h_st(B) ≤ h_λ + O_g(1), h_λ ≤ a·s + O_g(f^{1/4}(1+δ)), and h_λ ≤ a(s+δ) + O_{g,R}(1) for f ≤ R, with non-effective constants. |
| (C), TARGET:105–109, 139 | GAP_OR_UNVERIFIED_INPUT, inherited from (D) only | Given (D), a record failing (C) has f < (c_g/2β)^4 and then β(s+δ) < c_{g,R}, so finitely many records (M, s, H(B)) fail, CM included; this step is fully checked. |
| Finiteness of tuples failing (5) at C_g = g, TARGET:109, 139 | GAP_OR_UNVERIFIED_INPUT, inherited from (C) only | Given (C), a tuple failing (5) lies on an exceptional record, which bounds d, D and S_k and leaves finitely many (D, d, M, S_k(B), H(B)) per g; this step is fully checked. |

Blind countermodel search for (C), (D) and the finiteness claim: NO_COUNTEREXAMPLE_FOUND.

The scope sentences at TARGET:201–203 are accurate: the list is not computable and no all-degree bound for C_g follows.

## 2. Defects, gaps, imports

**U1 — UNVERIFIED_EXTERNAL_INPUT (un-staged Lean/Mathlib definitions).** TARGET:130–135 against UV:56–58, 79–81, 148–149, 263–271, 286–288.
- Missing: the Mathlib 4.34.1 meaning of `Ideal.ramificationIdx` in the form `w.asIdeal.ramificationIdx (𝓞 F)`, and of `NumberField.discr`, `topologicalKrullDim`, `Smooth`, `IsProper`, module pullback and the sheafified tensor.
- Affected: "charge vanishes" for F = E, "charge ≤ δ_E" and "base cost is 1" for F = ℚ, and the dictionary from conventional objects to `Big`, `HasNormalCrossings`, `CountingModel`, `Weil` and `logCanonicalBundle`, hence both right-hand rows of (D).
- Under the conventional reading (e(w/w∩𝓞_F), absolute discriminant, Krull dimension) I checked each one and they hold.

**U2 — UNVERIFIED_EXTERNAL_INPUT (toroidal/Satake/theta package).** TARGET:124, 126, 128; Faltings–Chai IV–V, Baily–Borel and Igusa are named but not staged.
- Missing propositions:
  - a smooth projective toroidal compactification of the fine level-three space over a number field;
  - λ extends as a line bundle with a multiple pulled back from an ample line on Satake, and the interior maps to Satake by an open immersion;
  - the extended frame of λ is the invariant-differential frame, so ‖e‖² = det Im τ up to a bounded unit;
  - a common even power of the level-four theta nulls is a section of a power of λ on a finer-level compactification, defined over a number field.
- Affected: all three inequalities of (D).
- Derived from first principles, so not part of the gap: the weight normalization (modular weight k ↔ λ^k, theta weight 1/2, hence coefficient exactly 1 in 2h_Θ ≤ h_λ + O(1)) and the growth exponent a of ‖e‖².
- The coefficient matters: a factor 2 in the left inequality of (D) would leave s unbounded on failing records.

**G1 — minor gap, TARGET:132.** "The principal polarization … extend[s] by the abelian scheme extension property" needs the extra standard step that an isomorphism Z → Z^∨ of abelian schemes that is a polarization generically is one on the special fibre. The spreading-out argument does not need an integral toroidal model: only the fine moduli scheme over ℤ[1/3] and a generic-fibre isomorphism spread over finitely many inverted primes.

**G2 — minor gap, TARGET:137.** The induction needs the image of (cut ∪ section divisor ∪ non-isomorphism locus) to be a proper closed subset of the stratum. This holds because X minus D_X is proper over the stratum, but it is not stated. Also unstated: the bounded-f tree must be built top-down, since b = ⌈R[k_0:ℚ]⌉ changes with each stratum's k_0.

**G3 — presentation, TARGET:105 vs 111.** s = S_M(B away from 3) is used before the descent to M that makes it well defined. The descent itself is correct: marked automorphisms are trivial, so the M-model is unique.

**G4 — tacit hypotheses, TARGET:139 (no defect).** "First row forces f bounded" uses β ≥ 1, δ ≥ 0, f^{1/4}(1+δ) ≥ 1 to absorb additive constants, and the s-coefficient β < 2β. "Second forces s, δ bounded" uses 2√f − 1 ≥ 1.

**Imports.**
- Moduli.md:3268–3319 and 3656–3713 (cited at TARGET:113) are explanatory. The target re-derives curvature, boundary growth, the field and prime bookkeeping and the cut induction at 126–137, and uses none of (169)–(172).
- D1.md:121–125 is load-bearing for Z(B). I re-derived it: for f(x,y) = (Ux−y, λx), f^∨Ξf = diag(λ,λ) and deg f = d^8, so Ξ is a principal polarization over the field of λ.
- CP-W3-036.md enters only through the definitions at 8–16 and inequality (5) as the tested statement.
- No inadmissible import found. Sections 1.2–1.3 and (P), (O) are not used in 103–140.

**Non-vacuity (outside the mandate).** The implication has content only if UV is consistent. I did not evaluate UV itself, including its `Weil` quantification over `FieldOfDefinition` structures.

## 3. Coverage and attacks

**Checked load-bearing interfaces**
- **UV quantifier order** (UV:284–298): b and η come before Z; u comes after Z and before C; C is uniform over all F, E, P; F is unrelated to K. Both applications are type-correct.
  - Row 1: F = E = Mk_0, b = 1, point field of degree 1, cost ≤ ([k_0:ℚ]f)^{1/4}(1+δ+δ_{k_0}).
  - Row 2: F = ℚ, point field ⊆ E of degree ≤ R[k_0:ℚ], Σ(e−1)log N ≤ log|disc E|.
- **`Weil`, `formula`, `ord`** (UV:180–249): with a = 1 this is the standard model height; finite supports, a unique extension y and the frame condition all hold.
- **`Hit`/`count`** (UV:166–178): y exists exactly at `Good` primes. Its image in the compactification is the unique extension of the moduli point, which is interior at good primes off 3 and the excluded set, so no hit occurs even through exceptional loci. Primes over 3 cost at most log 3. Summing f_w ≤ [E:M] gives count ≤ s + O(1).
- **Height bookkeeping** (TARGET:130): psef + (1/2a)·big is big; a section gives (3/2a)h_λ ≤ h_{K+D} + O(1); with L = lλ and η = 1/(2al) this leaves h_λ/a ≤ count + charge + C·cost + O(1).
- **Curvature** (TARGET:126):
  - From the quartic term of −log det(I−ZZ*), R(V,V̄,W,W̄) = −(tr VV*WW* + tr VW*WV*) ≤ 0, and the holomorphic sectional curvature is −2tr((VV*)²)/(tr VV*)² ≤ −2/a.
  - Gauss plus the frame sum give −Ric ≥ (2/a)ω.
  - Sign and scale check at a = 1: K + D = 2λ on modular curves.
  - 2/a is sharp on the diagonal modular curve, so the margin 1/(2a) is used.
- **Boundary** (TARGET:128): Schwarz gives det G·|z|² = O(|log|z||^{−2}) and ‖e‖^{4/a} = O(|log|z||²), which cancel exactly. A psh weight bounded above extends across divisors, then across codimension ≥ 2.
- **Pazuki Theorem 1.1** (pazuki_0907_1458v2.txt:75–84, 268–278): read verbatim. It gives h_F ≤ 2h_Θ − ½·avg log det Im τ − 2m, and det Im τ is bounded below on F_g by S.1–S.3. Level r = 4 is allowed.
- **Duality** (suzuki_2504_04993v3.txt:44–45): gives h_st(Z) = 8h_st(B) after semistable extension.
- **Descent and support** (TARGET:111): M ⊆ k; the descent is effective. Level three off 3 gives semistability, so bad places persist and s ≤ (d/f)S_k using Σ_{w|v} f_w ≥ 1. All of Z[3] is M-rational because ζ_3 ∈ M.
- **Compositum discriminant bound** (TARGET:137): δ_E ≤ δ + δ_{k_0}.
- **Final deductions** (TARGET:139): (C) gives H ≤ 2gd(1+S_k+δ) using f | d; failure of (5) on a finite record set gives (2d)^{1000} < H_max/g and d·S_k ∈ log ℕ bounded.

**Unchecked**
- U1: kernel-level Mathlib meanings.
- U2: the Faltings–Chai/Igusa existence and extension statements.
- Any replay of UV itself.
- TARGET §§1.2–1.3, 1.5 and the CP036 endpoint arithmetic (outside the declared boundary).

**Hardest attacks**

| Attack | Outcome |
|---|---|
| Hidden dependence of the cut or C on M or [M:ℚ] | None: Z is fixed by (X, D, L, model, b, η). Survived. |
| Unbounded polarization degree or M depending on the polarization | Z(B) is principal over M for every choice. Survived. |
| Coefficient attack on the "two uses" | Needs s-coefficient β < 2β, δ-coefficient β ≤ 2β√f, and f^{1/4} = o(√f); all hold with a factor-2 slack. Survived. |
| Hits at good primes via exceptional divisors, or extra count from ramification of E/M | Excluded by separatedness and the unweighted count. Survived. |
| Sign and normalization in Pazuki and in the Hodge weight | Survived; an additive normalization shift leaves the finiteness argument intact. |
| Degenerate cases: d = 1 (U = 0), zero-dimensional strata, s = 0, bad reduction only at 3, CM points | Survived. |
| Unconditional refutation of (C) | Not available: (C) is of Szpiro/abc strength, and on elliptic curves over ℚ it is implied by Szpiro's conjecture. |

## 4. Endpoint tests and counterexamples

No material counterexample found. No UNEXECUTED_WITNESS.

- **EXECUTED:** the target's finite block (TARGET:163–194) exits 0 and reproduces the values printed at 196–197: −455, −61500, 753571/492, 81/49, 2; means 3/32, 1/8, 0; circulant row (0, 1/2, 2, 1/2); (3,0,0,7,15,29) and (5,1,1,6,26,26). This block is outside claims (C), (D).
- **EXECUTED (independent):** the block identity f^∨Ξf = diag(λ,λ) with U^tU = (d−1)I_4 for three four-square choices. This uses a scalar stand-in and is weak; the hand derivation above is what I rely on.
- **EXECUTED (independent):** 1,500 random symmetric pairs in dimensions 1, 2, 3, 5, 8 gave holomorphic sectional curvature ≤ −2/a and bisectional curvature ≤ 0, with equality only at a = 1.
- **EXECUTED (independent):** 200,000 random parameter draws for the step (D) ⇒ (C) gave 0 violations of "failure ⇒ f < (c/2β)^4" and "failure with f ≤ R ⇒ β(s+δ) < c_R".
```

## 5. DO-NOT-REDO & KILL CRITERIA

`PENDING` (Layer-2 scientific disposition awaits eligible non-author-lineage scientist sign-off per `private-archive` v1.1 §4).

```yaml
completion_record:
  proved: "Quoted Section 1 verdicts (Fable blind 3rd-family): (D) GAP_OR_UNVERIFIED_INPUT (conditional on UV:284-298 + U1-U2); (C) GAP_OR_UNVERIFIED_INPUT inherited from (D) only (step (D)=>(C) fully checked); finiteness of tuples failing (5) at C_g=g GAP_OR_UNVERIFIED_INPUT inherited from (C) only (step (C)=>finiteness fully checked). Blind countermodel search: NO_COUNTEREXAMPLE_FOUND. Section 4 controls EXECUTED (0 violations)."
  open_assumptions: "U1 (TARGET:130-135 vs UV:56-58,79-81,148-149,263-271,286-288 un-staged Lean 4.34.1 Mathlib meanings); U2 (TARGET:124,126,128 un-staged Faltings-Chai IV-V / Baily-Borel / Igusa toroidal/Satake/theta package); G1 (TARGET:132 special-fibre polarization); G2 (TARGET:137 properness of X minus D_X and top-down bounded-f tree); G3/G4 presentation/tacit bounds; UV antecedent consistency not evaluated."
  hunches: "none"
  refuted: "None found (no FALSE_STATEMENT, no BROKEN_PROOF, no material counterexample)."
  do_not_redo: "PENDING (awaiting Layer-2 non-author-lineage scientist sign-off)"
  gate_c_delta: "+0/6, +0/41"
  gate_d_delta: "+0/6, +0/41"
  research_leverage: "PENDING (awaiting Layer-2 non-author-lineage scientist sign-off)"
  audit_needed: "Layer-2 non-author-lineage disposition; optional Lean 4.34.1 Mathlib definition probe for U1 and primary-text staging for U2 (Faltings-Chai IV-V, Baily-Borel, Igusa)."
  next_attack: "PENDING (awaiting Layer-2 non-author-lineage scientist sign-off)"
  deliverables_sha256:
    target_audited: "attacks/wave-23/astra63_w23_w3_projected_counting_p_and_price5.md 17354759019deaee00e4f64a2bb6e3f377d3630a53c0820036723d4e588bde53"
```
