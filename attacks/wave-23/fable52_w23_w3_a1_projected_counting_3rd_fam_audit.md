# Wall 3 A1 Projected Counting & Determinant Boundary Blind 3rd-Family Audit (Fable, Contract v1.1)

**Layer-1 Mechanical Archive (Neon, operational-only per `private-archive` v1.1 §4).**
**Target:** `attacks/wave-23/astra63_w23_w3_projected_counting_p_and_price5.md:20-102, 211-224` (commit `dbe049184ae65bba154d89a987037a39dc89d2b8`, SHA-256 `17354759019deaee00e4f64a2bb6e3f377d3630a53c0820036723d4e588bde53`), claims `(P)`, local lemma, implication for `CP-W3-036.md:26-31`, rank counterexample, and fixed-level local determinant barrier.
**Referee lineage:** Fresh isolated 3rd-family blind referee (`Fable`, read-only, `SI_BLIND_WORKER=1`, `$0` Bedrock).
**Scientific disposition (`Layer 2`):** `PENDING` (awaiting eligible non-author-lineage scientist sign-off; Neon adds zero generalized barriers, promotions, or Gate changes).

---

## 1. LOAD-BEARING PROVED

- **Quoted literal verdicts & strongest supported claims (Section 1 verbatim):**
  1. `Projected-count theorem (P), TARGET_W3_P_PRICE5.md:22–32, proof 34–71 and 96–101`: **`SURVIVED_HOSTILE_AUDIT` (paper level, `exec: false`, no machine check)** — "For every number field k, semistable polarized Y/k of dimension <= g and k-surjection onto a geometrically simple B with rational B[3], at most V^(32g) points of B are images of k-points of height <= H/V^2, given the staged statements listed in §3." `[theorem | verified_3fam_paper | universal]` · `exec: false`
  2. `Local lemma, TARGET:75–94`: **`SURVIVED_HOSTILE_AUDIT`** — "On a Moret-Bailly lattice of the even bundle nL_C, any N K_w-rational rows lose at least c_w*n/(27*lambda) per row whenever Q^{-1}*alpha not in nU_0^v, with no loss at primes dividing n." `[theorem | verified_3fam_paper | universal]` · `exec: false`
  3. `Implication for CP-W3-036.md:26–31`: **`SURVIVED_HOSTILE_AUDIT`** — "Interface (P) of CP-W3-036 holds with room to spare: y, V and the threshold H(Y)/V^2 are identical, and V^(32g) <= V^(64g) because V >= 2^100." `[implication | verified_3fam_paper | universal]` · `exec: false`
  4. `Rank counterexample, TARGET:213`: **`SURVIVED_HOSTILE_AUDIT` (instance)** — "Sixteen points (iP,iP) on E^2 have distinct first images, yet the 16 sections of the level-four product class have evaluation rank <= 8; distinct images do not give full ambient rank." `[counterexample | verified_3fam | instance]` · `exec: true`
  5. `Fixed-level local determinant barrier, TARGET:215–223`: **`SURVIVED_HOSTILE_AUDIT` (class: n even, n | l)** — "For split multiplicative reduction of length l divisible by n there are integral columns and K_w-rational rows with unit determinant, also for p | n; no positive length-only saving holds for all row sets at fixed degree." `[counterexample | verified_3fam_paper | class]` · `exec: false`
- **Referee-executed controls (`Section 4`, `exec: true`):** Replay of `TARGET:163-194` matches printed values; independent rank-one local lemma minimum-order table for `n = 4` (`l = 1, 2, 3, 6, 4, 8, 12`) matches `N*n/(27*lambda)`; `P = (1,3)` on `y^2 + xy = x^3 + x^2 + 10x` and `l = n = 4` barrier data executed.
- **Gate C / Gate D delta:** `+0/6, +0/41` each.

## 2. CONDITIONAL / PARTIAL / NUMERIC

- **Unchecked upstream proofs behind verbatim staged statements (`Section 3` quoted):** Bost §4.3.2 for Pazuki 3.4, Autissier for GR 3.6, Raynaud/Suzuki duality, proofs of dJS Thm A and B, Bosch-Lutkebohmert behind FRSS.
- **Exposition / citation items closed by referee re-derivation (`Section 2` quoted):** `TARGET:38 -> CP-W3-028.md:8-52`, `TARGET:63 -> CP-W3-031.md:31-52`, `TARGET:40,59,71,96 -> D1.md:121-127,154-183`; terse steps supplied at `TARGET:79` (FRSS inversion pullback + evenness `n = 0 mod 4`), `TARGET:77` (MB models required; wrong-lattice note in §4), and `TARGET:36` (Haar expectation for non-Galois `k`).
- **Load-bearing `UNVERIFIED_EXTERNAL_INPUT`:** None outside the verbatim staged statements.
- **Machine check:** No Lean or kernel replay exists for `(P)`.

## 3. HUNCHES & UNEXPLORED BRIDGES

None (blind referee return).

## 4. FAILED / REFUTED / NEGATIVE REGISTER

No mathematical break or counterexample to any of claims 1–5 was found. Section 4 records a hand-computed wrong-lattice sensitivity note (not a counterexample to the target, which uses MB lattices): on the identity-component lattice of the Tate curve (`n=4, l=1`), the `3/16` per-row saving disappears.

### Frozen Verbatim 4-Section Return (Fable, Blind 3rd-Family)

```markdown
## 1. Scoped verdicts

| # | Claim | Verdict | Strongest claim still supported |
|---|---|---|---|
| 1 | Projected-count theorem (P), TARGET_W3_P_PRICE5.md:22–32, proof 34–71 and 96–101 | **SURVIVED_HOSTILE_AUDIT** (paper level, `exec: false`, no machine check) | For every number field k, semistable polarized Y/k of dimension ≤ g and k-surjection onto a geometrically simple B with rational B[3], at most V^(32g) points of B are images of k-points of height ≤ H/V², given the staged statements listed in §3. |
| 2 | Local lemma, TARGET:75–94 | **SURVIVED_HOSTILE_AUDIT** | On a Moret–Bailly lattice of the even bundle nL_C, any N K_w-rational rows lose at least c_w·n/(27λ) per row whenever Q⁻¹α ∉ nU₀^∨, with no loss at primes dividing n. |
| 3 | Implication for CP-W3-036.md:26–31 | **SURVIVED_HOSTILE_AUDIT** | Interface (P) of CP-W3-036 holds with room to spare: y, V and the threshold H(Y)/V² are identical, and V^(32g) ≤ V^(64g) because V ≥ 2^100. |
| 4 | Rank counterexample, TARGET:213 | **SURVIVED_HOSTILE_AUDIT** (instance) | Sixteen points (iP,iP) on E² have distinct first images, yet the 16 sections of the level-four product class have evaluation rank ≤ 8; distinct images do not give full ambient rank. |
| 5 | Fixed-level local determinant barrier, TARGET:215–223 | **SURVIVED_HOSTILE_AUDIT** (class: n even, n ∣ l) | For split multiplicative reduction of length l divisible by n there are integral columns and K_w-rational rows with unit determinant, also for p ∣ n; no positive length-only saving holds for all row sets at fixed degree. |

No counterexample to any of the five was found.

## 2. Defects, gaps and imports

No mathematical break was found. Every item below is a citation or exposition defect that I closed by an independent derivation, or an import whose hypotheses I checked at the use site.

**Non-admitted documents cited for load-bearing steps (closed by re-derivation):**
- **TARGET:38 → CP-W3-028.md:8–52.** The non-liftability of the reduction identification rests on a CP conclusion.
  - Elementary route verified: [p]/p is the identity plus a strict contraction on the disk of ideal π^a exactly when a(p−1) > e; the glued formal division then algebraizes.
  - Cross-check: the ideal (π^a) has nilpotent divided powers iff a > e/(p−1), and the Hodge filtration is saturated (Grothendieck–Messing).
  - At the use site a = 1 and e_w = e_v ≤ d < ℓ−1, so the inequality is strict.
- **TARGET:63 → CP-W3-031.md:31–52.** The archimedean saving G rests on a CP conclusion. I re-derived the order nq₀ of v/n, the modulus bound exp(πn(ρ²s²+2sθ)), the coefficient bound exp(−πn(θ+l/(nq₀))²/ρ²), the distance 3/16, and G ≥ n/(2048md) ≥ ny/1024.
- **TARGET:40, 59, 71, 96 → D1.md:121–127, 154–183.** I re-derived:
  - the principal eightfold form (pullback diag(λ,λ), map of degree d⁸);
  - the determinant degree identity and its sign;
  - the sup bound S_σ;
  - the combined error ≤ 512(m+1)²(H+m+log b);
  - the good-model base-change scaling.
- **TARGET:32 → CP-W3-031, CP-W3-032.** Explanatory only; nothing is used from them.

**Terse steps where I had to supply an argument:**
- **TARGET:79.** The staged FRSS text does not state the triple of the inversion pullback. Transport of structure gives ([−1]\*M, λ, u′ ↦ [−1]\*c(−u′)), and the cocycle relation of FRSS Thm 3.10 then gives c(u′)c(−u′) = t(u′,λu′). With that, the proof of dJS Prop. 9.1 goes through unchanged for non-principal classes. Evenness of the bundle (power n/2 of the Poincaré pullback, n ≡ 0 mod 4) is essential: a merely symmetric bundle centres the quadratic term at a half-period and breaks integrality of α(z_i) in (B).
- **TARGET:77.** Pazuki 3.4(iii) compares two MB models of the same (A, L, F) over the same field. The enlarged marked set needs "forget the extra section, then 3.4(iv)"; the text says this, and it is valid. The lemma is false on a merely semiabelian lattice (see §4), so J in (A) must be taken on MB models, as TARGET:54 does.
- **TARGET:36.** The weight averaging is stated in one sentence. For non-Galois k the pairs (τ, ι) are not in bijection with pairs of embeddings, but the Haar expectation over embeddings of the algebraic closure gives exactly Σ_τ G_τ = Σ_{v good, ℓ>d+1} ([k_v:ℚ_ℓ]/d)(1−1/e_M) log ℓ.

**Unstaged standard background (implication stated, hypotheses checked; not tagged UNVERIFIED_EXTERNAL_INPUT):**
- **TARGET:92.** Mumford's perfect commutator pairing on K(nL_C) in characteristic zero, used to give every character of the cyclic level subgroup multiplicity N/h₀.
- **TARGET:67, 71, 75.** Uniqueness of the semiabelian model, the Néron mapping property, semistable plus potentially good implies good, and unramified splitting of the torus.
- **TARGET:38.** Rigidity of homomorphisms of abelian schemes over Artin bases and Grothendieck existence.

**UNVERIFIED_EXTERNAL_INPUT:** none that is both load-bearing and outside the verbatim staged statements. I did not check the proofs behind those statements (see §3).

**Unverifiable references with no mathematical effect:**
- TARGET:213 cites Note_E5R3.md:121, which is not staged.
- TARGET:196 cites CP-W3-028:15–21 for "P nontorsion"; I verified it directly (x(2P) = 81/49, good reduction at 7, e = 1 < 6).

## 3. Interfaces checked and unchecked; attacks

**Checked, with hypotheses matched at the use site:**
- **Pazuki Def. 3.1 and Thm 3.4(i)–(v)** (verbatim): L symmetric ample, K(L^⊗2) finite flat, probability-Haar L² norm. Its h_F uses the (2π)^(−g) norm, so h_D = h_st + (a/2) log π as in TARGET:59.
- **Gaudron–Rémond §2.2, §2.3, Prop. 3.6** (verbatim): complement isogeny of degree ≤ h⁰(C,L)², one-sided isogeny inequality, and avg ρ⁻² ≤ 11 max(1, h, log deg) with h = h_D. The two-sided isogeny bound follows by adding duality.
- **Suzuki Thm 1.1** (verbatim): h(A) = h(A^∨).
- **de Jong–Shokrieh Thm A, Thm B, (1.7)**: h_F there is the original normalization (checked against their elliptic formula), and b is ℤ-valued in local units. This gives Σ c_w·moment ≤ 8h_st(C) + 8aκ₀ and the lower bound −κ₀·dim for the complement.
- **de Jong–Shokrieh Lemma 7.1, Cor. 7.2, (6.7)–(6.9), (7.2), (8.2)–(8.3), proof of Prop. 9.1, Props 10.2–10.3.**
- **FRSS Thm 3.10 and Prop. 3.19.**
- **Arithmetic** (also executed):
  - 32m²n ≤ V² and (32m)^m·b ≤ V^(32g) for m ≤ 16g;
  - log b ≤ 256(m+1)²H′;
  - both inequalities in (A);
  - C(j+r, r+1)(2m/n)^r ≤ j/2;
  - ν_{2a} ≥ (2/√(2a))^(2a);
  - cyclic means equal the stated closed forms with minimum 2/27 at h₀ = 3;
  - the y/4 discard and the Cauchy constant 2²⁹.
- **Structural steps re-derived:**
  - case split on y;
  - ζ₃ ∈ k;
  - small-prime cost ≤ 12d and bad-prime cost ≤ dS;
  - tame composita of index e_v;
  - the zero-estimate recursion (degree sums, pigeonhole on dimensions, stabilizer cosets, conjugate intersection, coset count b_C/b_C′);
  - C → B onto;
  - h_st(C)⁺ ≤ 16H + 2m + log b;
  - the good-place argument: D_v good, identical reductions, r > 0, degree of V ≤ 2^r·deg C, conormal filtration, cokernel ≥ jN/2;
  - the local lemma: frame expansion, Gauss norm, minimization, descent of the μ_{nq₁} action, exact multiplicities, termwise bound;
  - Minkowski λ_w ≤ r|Φ_w|^(1/r) and moment ≥ |Φ_w|^(1/r)/32.

**Unchecked:**
- The proofs behind the staged statements: Bost §4.3.2 for Pazuki 3.4, Autissier for GR 3.6, Raynaud/Suzuki duality, the proofs of dJS Thm A and B, and Bosch–Lütkebohmert behind FRSS.
- Everything outside the declared lines: TARGET §§1.1, 1.4, 1.5 (including the UV import and (C)–(E)) and CP-W3-036 beyond lines 26–31.
- No Lean or kernel replay exists for (P).

**Hardest attacks and outcomes:**
1. Exact rank-one test of the local lemma on the Tate model, over all integer row sets — survived (figures in §4).
2. Wrong-lattice attack on "canonical norm ≤ 1 everywhere" — the lemma fails on the identity-component lattice; the finite-flat clause of Pazuki Def. 3.1 excludes it.
3. Half-period centre attack on the quadratic correction — killed by evenness of nL_C.
4. Isogenous conjugate (ℚ-curve type): C the graph of an isogeny B → B^τ, hoping for r = 0 — r = 0 forces the isogeny to reduce to the identification, which saturation forbids for ℓ > d+1.
5. Boundary depth a = e/(p−1), the quartic example at 5 in CP-W3-028.md:56–58 — not reachable, since primes ℓ ≤ d+1 are discarded and e_v ≤ d.
6. Non-Galois k against the weight count — the identity is exact.
7. Diagonal rows against full rank — the recursion moves to the diagonal subgroup; this is the target's own restriction example.
8. Projector denominators at p ∣ nq₁ — none occur, because the character part of a column is literally a subseries of the original Laurent series.
9. Dimension count in the moving case, m = 16g against exponent 32g — holds with equality in the exponent.
10. Statement-level countermodel search (UNEXECUTED_WITNESS, analytic only):
    - Torsion growth in division fields unramified at the bad primes: the regime S ≥ H forces N ≲ 12.
    - Lehmer-type points (1/N)Q over growing fields: fewer than d small points against a bound polynomial in d of degree 32g.

    Neither gives a counterexample.

## 4. Endpoint tests and counterexamples

- **Replay of the `exec: true` block, TARGET:163–194 — executed, matches.**
  - Elliptic data: −455, −61500, 753571/492, 81/49, 2.
  - Cyclic means: 3/32, 1/8, 0.
  - Order matrix: circulant with first row (0, 1/2, 2, 1/2).
  - Genus-two counts: (3, 0, 0, 7, 15, 29) and (5, 1, 1, 6, 26, 26).

  The block tests only these finite data. It does not test (P), and for the barrier it checks minimal term orders, not a determinant.
- **Local lemma in rank one — executed.** For n = 4 the minimum over integer row sets of the determinant's minimal term order, against the lemma's total N·n/(27λ):

  | l | minimum order | lemma bound |
  |---|---|---|
  | 1 | 3/4 | 16/27 |
  | 2 | 1/2 | 8/27 |
  | 3 | 1/4 | 16/81 |
  | 6 | 1/6 | 8/81 |
  | 4, 8, 12 | 0 | 0 (no admissible α) |

- **Rank counterexample, TARGET:213 — verified by hand, data executed.** P = (1,3) lies on y² + xy = x³ + x² + 10x and 2P is nontorsion. The product class has degree 2 on the diagonal, so level four restricts to degree 8 and the rank is ≤ 8 < 16.
- **Barrier, TARGET:215–223 — verified by hand; the l = n = 4 control executed.**
  - F_j satisfies F_j(u) = q^(n/2)·uⁿ·F_j(qu), which is the equation of u^(−n/2)θⁿ.
  - The corrected order (lk+nz)²/(2nl) vanishes at row i only for k = i, so the diagonal entries are units and all others have order ≥ l/(2n).
  - The determinant relative to the MB lattices is independent of the rigidification.
  - The curves y² + xy = x³ + 2^(l/2)x have c₄ odd, ord₂Δ = l, and tangents y = 0, y = x at the node.
- **Wrong-lattice counter-model — hand computation, not executed.** On the Tate curve with n = 4, l = 1, the sections π^(−dist(j,4ℤ)²/8)·F_j are integral on the identity component. On that lattice every rational row has an order-zero term in every column, so the saving 3/16 per row disappears. This is not a counterexample to the target, which uses MB lattices; it shows the lemma cannot be moved to Néron-connected lattices.
- **Endpoint to CP-W3-036.md:26–31.** Immediate from claim 1.
```

## 5. DO-NOT-REDO & KILL CRITERIA

`PENDING` (Layer-2 scientific disposition awaits eligible non-author-lineage scientist sign-off per `private-archive` v1.1 §4).

```yaml
completion_record:
  proved: "Quoted Section 1 verdicts (Fable blind 3rd-family): all 5 target claims SURVIVED_HOSTILE_AUDIT (paper level, exec: false, no machine check): (1) Projected-count theorem (P) TARGET:22-32,34-71,96-101; (2) Local lemma TARGET:75-94; (3) Implication for CP-W3-036.md:26-31; (4) Rank counterexample TARGET:213 (instance); (5) Fixed-level local determinant barrier TARGET:215-223 (class: n even, n|l). Section 4 finite replay and rank-1 local lemma controls EXECUTED."
  open_assumptions: "Upstream proofs behind verbatim staged primary statements (Bost 4.3.2 for Pazuki 3.4, Autissier for GR 3.6, Raynaud/Suzuki duality, dJS Thm A/B proofs, Bosch-Lutkebohmert behind FRSS); no Lean or kernel replay exists for (P); wrong-lattice sensitivity note in Section 4 (MB lattices required)."
  hunches: "none"
  refuted: "None found for claims 1-5 (all 5 SURVIVED_HOSTILE_AUDIT; no counterexample found)."
  do_not_redo: "PENDING (awaiting Layer-2 non-author-lineage scientist sign-off)"
  gate_c_delta: "+0/6, +0/41"
  gate_d_delta: "+0/6, +0/41"
  research_leverage: "PENDING (awaiting Layer-2 non-author-lineage scientist sign-off)"
  audit_needed: "Layer-2 non-author-lineage disposition (Fable/Carbon sign-off on promotion/closure of (P)); Lean formalization required for kernel credit."
  next_attack: "PENDING (awaiting Layer-2 non-author-lineage scientist sign-off)"
  deliverables_sha256:
    target_audited: "attacks/wave-23/astra63_w23_w3_projected_counting_p_and_price5.md 17354759019deaee00e4f64a2bb6e3f377d3630a53c0820036723d4e588bde53"
```
