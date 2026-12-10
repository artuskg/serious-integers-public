# Wave 11 R8 — smooth models and the two notions of genus

**PARTIAL — BLOCKED ON SPECIFIC LEMMAS.** The unconditional implication `MordellPlaneCurves.Statement → EffectiveMordell.Statement` remains open in Lean 4.34.1. The kernel verifies that every archive smooth curve has exactly the same regular differentials whether regularity is tested on its stalks or on all its normalized valuation rings. It also verifies a bijection between the normalized places and the points with discrete valuation stalks. Two obligations remain for the full arrow, and neither has a known counterexample in this investigation. [Regular forms](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L810-L838) · [Place correspondence and divisor formula](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L654-L726) · [Exact arrow](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L1099-L1112)

## Exact residual

Let `k` denote the archive’s `EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers`, the algebraic closure of the rationals. The kernel proves both equivalences below. The propositions on their right are given in full in the fresh consumer at the end of this report. [Archive definitions](../../statements_only/statements_only/EffectiveMordell.lean#L24-L37) · [Geometric equivalence](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L1062-L1095) · [Arrow equivalence](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L1099-L1112)

```lean
SmoothCurve.PlaneGenus ↔ Realization ∧ Comparison
(MordellPlaneCurves.Statement → EffectiveMordell.Statement) ↔
  (MordellPlaneCurves.Statement → Realization ∧ Comparison)
```

1. **Smooth proper model.** For every field `K : Type` over `k`, every transcendental `t : K` with `FiniteDimensional k⟮t⟯ K`, and every `g : ℕ` with `2 ≤ g` and archive `Genus K g`, construct an archive `C : SmoothCurve k` and `Nonempty (K ≃ₐ[k] C.field)`. The curve carries the archive’s smooth relative-dimension-one, proper and geometrically integral structure. This model obligation places no condition on `C.genus`. [Model type](../../statements_only/statements_only/EffectiveMordell.lean#L72-L91) · [First obligation](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L1062-L1067)
2. **Genus threshold on an existing model.** For every such archive curve `C` and every transcendental `t : C.field` with `FiniteDimensional k⟮t⟯ C.field`, prove `(∃ g : ℕ, 2 ≤ g ∧ Genus C.field g) ↔ 2 ≤ C.genus`. On the left, one integer threshold must work for every sufficiently large-degree signed divisor. On the right, `C.genus` is the archive’s `finrank k C.forms`. The stronger classical formula `Genus C.field C.genus` would suffice here. The forward direction would then follow from uniqueness of the eventual genus, and the reverse direction could take `g = C.genus`. [Signed divisors](../../statements_only/statements_only/EffectiveMordell.lean#L29-L32) · [Regular genus](../../statements_only/statements_only/EffectiveMordell.lean#L85-L91) · [Genus uniqueness](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L995-L1005) · [Second obligation](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L1068-L1070)

The second displayed equivalence retains the arithmetic premise on both sides. Thus proving both geometric facts unconditionally suffices, while deriving them under the original height statement already gives the literal arrow. The archive asks about irreducible equations with two field generators and a transcendental first coordinate. It allows singular affine equations and asks for a smooth *proper model of the field*. An argument confined to smooth plane equations would miss part of this quantifier. [Source height predicate](../../statements_only/statements_only/MordellPlaneCurves.lean#L38-L47) · [Target quantifier and conjuncts](../../statements_only/statements_only/EffectiveMordell.lean#L98-L111)

## What the kernel proves

| Passage | Unconditional result |
|---|---|
| Arithmetic | The scalar maximum bound and the two coordinate bounds are equivalent with the archive’s constants and all number-field quantifiers intact. In particular `EffectiveMordell.Statement ↔ MordellPlaneCurves.Statement ∧ SmoothCurve.PlaneGenus`. The earlier Wave 5 audit identified this extra conjunct. [Height equivalence](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L1023-L1039) · [Earlier audit](../wave-05/gateb_lean_audit_uncond_r8r9_astra.md#L5) |
| Equations and marked fields | The archive presentation is finite over its first transcendental coordinate. Conversely, a primitive element and an irreducible polynomial relation give such a plane presentation of any finite extension of `k⟮t⟯`. The evaluation kernel for an irreducible relation is its principal ideal. A strictly larger prime would be maximal in the affine plane, forcing the first coordinate to be constant by the Nullstellensatz. Passing to fraction fields gives an isomorphism preserving both coordinates. [Finiteness and existence](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L58-L94) · [Kernel and marked isomorphism](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L141-L207) |
| Actual places and uniqueness | A height-one prime of the integral closure of the affine coordinate ring supplies a normalized, surjective valuation trivial on the nonzero constants. Divisors supported at that place have arbitrary integral degree. Every eligible presentation therefore has at most one eventual genus. Both pole-space ranks and `Genus` transport under base-field algebra isomorphisms. [Place construction](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L98-L130) · [Transport](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L239-L274) · [Uniqueness](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L995-L1005) |
| Stalks and valuations | Relative smoothness of dimension one gives cotangent dimension at most one at every stalk. The local criterion yields a field or a discrete valuation ring. Properness provides a center for each archive place. Separatedness makes the local-ring embedding determine its point. Surjectivity onto the integral value group fixes the normalization. These facts give the place–DVR point bijection. [Stalk dimension](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L354-L419) · [Center](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L439-L473) · [Normalization and uniqueness](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L552-L652) · [Bijection](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L654-L678) |
| Signed divisors | Reindexing along that bijection preserves every coefficient, the total degree, the pole-space rank and the same witness `N : ℤ`. The resulting iff uses the canonical valuation of the maximal ideal of each DVR stalk. [Canonical stalk valuation](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L500-L528) · [Exact divisor iff](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L683-L726) |
| Kähler differentials | On an embedded local subalgebra, the archive span of `c • du` is exactly the image of its Kähler module in the field differentials. Field stalks impose no restriction. Hence `C.forms` equals the intersection over all normalized valuation rings, and `C.genus` is invariant under a base-field isomorphism of curve fields. [Local image](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L306-L345) · [Transport and intersection](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L782-L838) |
| Rational-field control | If `Genus (RatFunc k) g`, then `g = 0`. The degree-at-most-`n` polynomials give `n+1` independent functions with poles bounded by `n` times the normalized infinity place. Choosing `n` past the threshold with `n ≥ g` forces positive finite rank and gives the result. The irreducible horizontal line `X 1 = 0` consequently fails `HasLargeHeight`, even though `(RatFunc.X, 0)` is a valid marked presentation. The rational-field theorem is a uniqueness statement conditional on the eventual formula. [Rational-field proof](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L848-L928) · [Line test](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L1007-L1021) |

The inspected Mathlib revision supplies the integral closure of the affine line, relative normalization, the properness of a finitely generated Proj, and the valuative criterion used here. The inspected interfaces do not directly produce the required smooth proper geometrically integral model with the specified function-field isomorphism. A case-insensitive search of the pinned `Mathlib` source tree for `Riemann.{0,6}Roch|Serre.{0,3}duality` returned zero matches. This records the scope of the source search. The exact outstanding propositions are the two above. [Function-field integral closure](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/FunctionField.lean#L88-L135) · [Relative normalization](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/Normalization.lean#L121-L133) · [Properness of Proj](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Proper.lean#L366-L373)

## Verification and custody

The source pin was `8502883a89a2d1f9b9a0b3eaaf60e9f4f826f66f`. During verification the shared branch advanced to `271717c9560a6afb224e21439d81485f652fe89a`. Both archive sources, the prior R8 modules and Wave 5 audit, the compiler toolkit, and both wiki tools still matched the requested pin byte for byte. Each imported archive source also matched its original TAR member, freshly built source copy and cache stamp. The delivered source matched the toolkit’s actual compile input. Lean was `4.34.1` at `5045d0056413266e57c625dcd7c365b10e377c52`. Mathlib was at `d13f23b723b8a846827a245b89c10fc7d3f11612`. [Imports and options](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L1-L15) · [Earlier conditional R8](../lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean#L38-L65) · [Earlier decomposition](../lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean#L346-L364)

| Check | Result |
|---|---|
| Toolkit compile, timeout 180 s | Exit 0 in 14.017 s. Zero errors, zero warnings. The sole heartbeat setting is `800000`. Direct imports are `Mathlib`, `MordellPlaneCurves`, and `EffectiveMordell`. |
| `leanchecker -v` | Exit 0 in 7.559 s. Replayed `DirectArrow_W11_R8_Unconditional_Complete` against the two rebuilt archive objects and the pinned library objects. |
| Stored-declaration audit | Exit 0 in 12.791 s. Checked all 95 stored declarations, including 88 theorem constants. Zero target-owned declarations depend on `sorryAx` or any custom axiom. Of the 95, 87 use `propext`, `Classical.choice` and `Quot.sound`, seven use only `propext` and `Quot.sound`, and one uses no axioms. |
| Transitive dependency scan | Zero references to either imported archive’s lowercase `.statement` proof anywhere in the target dependency closure. Both positive controls contained `sorryAx`, 2/2 passed. The toolkit also type-checked the exact height equivalence and the exact target decomposition. |
| Fresh consumer | Exit 0 in 6.581 s, zero errors and zero warnings. Ten theorem assignments and one independent horizontal-line presentation passed. A separate scan of all 95 declaration types returned zero matches for the literal arrow, zero for bare `PlaneGenus`, and one for the named positive height control. |

The toolkit assigned `[lean-direct]` to the checked module. Its strongest R8 theorem is the equivalence displayed above. The existing prose derivation of the full implication uses smooth-model existence and Riemann–Roch. No full-arrow kernel certificate or mathematical refutation emerged here. *Toolkit audit* *(private archive)* · [Earlier derivation](../../wiki/pages/10-verified-building-blocks.md#L517-L519)

| Artifact | SHA-256 |
|---|---|
| Original `statements_only.tar` | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| `MordellPlaneCurves.lean` | `c13055d5ae5ec9e3734edc6b80d12c4aab876976b381642a136bb65ffc3b9b47` |
| Rebuilt `MordellPlaneCurves.olean` | `5980036346ca781c50774f24f5eb816b113aad3b4460b671cbce102014e90c1a` |
| `EffectiveMordell.lean` | `ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a` |
| Rebuilt `EffectiveMordell.olean` | `3fd567810eb1710abc31ec9734dff6057939ab7f708830de21a40ab4c26c4d22` |
| `Mathlib.olean` | `14aeb8d4c69f45d6d9a29adf04bb5fa23de9a50e1ca7afe3e26316abc69146fe` |
| Compiler toolkit | `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9` |
| Delivered Lean source, 54,568 bytes | `ea1a08f1dc944ee00f3dbc3055dead06f875bf2c05c85c15c0430b3f072900ea` |
| Replayed module object | `24686b8799c8d3a7d8bfe0735f35cd1211e140baf0817e9d7735e10efbae818d` |
| Toolkit compile log | `01ba4719c80b6fe911b091a7c05124b64eeece964e09c058ef8f9805daca546b` |
| Kernel replay log | `336f9420f6e645d48ee49d92fabff0cd6964da8f176264f5f022655429ea3283` |
| Stored-declaration and control log | `1967256849413f40629c29001e4aea7b6f1ab88f80964e0a2f43d9e3c6d47e99` |
| Fresh consumer source | `aae2ecb1cfaa411711a404412a65a34a8d1587247e862565ebf951e46be0ad03` |
| Fresh consumer output | `285c4eda58a1919c7026ada3fb392e1d73c5b783976e1f3c377a80954d5088c2` |

## Wiki intake

The single submission `20261211-022801_astra-w11-r8_places-and-genus_6020.md` has SHA-256 `ef38084eba84eea8a502f38dddfe37411b6353c9e50e2c7e4c93d196d28df7a2`. The command `uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math` exited 0. It reported 23 pages, 41 inventory rows, zero broken internal links, 97 valid ledger/archive pairs and three pending entries. All 13 attack checks, the arithmetic framework and the B13 SymPy certificate passed. The validator output has SHA-256 `79406dd99d4836fe4701b164f6f13048f3d9f013911ff6074976d98d939c6c44`. [Wiki checks](../../wiki/tools/validate_wiki.py#L161-L186)

## Reproduction

The compile can be reproduced at the pin, with the delivered file present and the pinned toolchain and cache configured. The consumer search path comprised the new module object directory, the rebuilt archive object directory and the toolkit’s eight pinned package roots.

```sh
LEAN4341_WORK_DIR="$DEPS" python3 tools/lean_4341_toolkit.py compile \
  attacks/lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean \
  --timeout 180 --out-dir "$GATE" \
  --expect-theorem 'W11R8.mordellPlaneCurves_iff_plane : MordellPlaneCurves.Statement ↔ EffectiveMordell.Arithmetic.CurveHeights.Plane' \
  --expect-theorem 'W11R8.effectiveMordell_iff_height_and_planeGenus : EffectiveMordell.Statement ↔ MordellPlaneCurves.Statement ∧ EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus'
LEAN_PATH="$GATE/lib:$DEPS/lib:$DEPS/pinned-deps" "$LEAN" -j2 FreshR8.lean
```

<details>
<summary>FreshR8.lean — complete consumer, including the positive and negative controls</summary>

```lean
import DirectArrow_W11_R8_Unconditional_Complete

set_option autoImplicit false
set_option maxHeartbeats 800000
open EffectiveMordell.Arithmetic EffectiveMordell.Arithmetic.PlaneModel
open IntermediateField MvPolynomial
namespace FreshR8

private abbrev k := AlgebraicNumbers

private def Realization : Prop :=
  ∀ (F : Type) [Field F] [Algebra k F] (t : F),
    Transcendental k t → FiniteDimensional k⟮t⟯ F →
    ∀ g : ℕ, 2 ≤ g → Genus F g →
    ∃ C : SmoothCurve k, Nonempty (F ≃ₐ[k] C.field)

private def Comparison : Prop :=
  ∀ (C : SmoothCurve k) (t : C.field),
    Transcendental k t → FiniteDimensional k⟮t⟯ C.field →
    ((∃ g : ℕ, 2 ≤ g ∧ Genus C.field g) ↔ 2 ≤ C.genus)

example : SmoothCurve.PlaneGenus ↔ Realization ∧ Comparison :=
  W11R8.planeGenus_iff_realization_and_comparison

example : (MordellPlaneCurves.Statement → EffectiveMordell.Statement) ↔
    (MordellPlaneCurves.Statement → Realization ∧ Comparison) :=
  W11R8.r8_iff_realization_and_comparison

example : EffectiveMordell.Statement ↔ MordellPlaneCurves.Statement ∧ SmoothCurve.PlaneGenus :=
  W11R8.effectiveMordell_iff_height_and_planeGenus

example : MordellPlaneCurves.Statement ↔ CurveHeights.Plane :=
  W11R8.mordellPlaneCurves_iff_plane

example (C : SmoothCurve k) : C.forms =
    ⨅ v : Place C.field, SmoothCurve.formsOn (K := C.field) k {a : C.field | v.1 a ≤ 1} :=
  W11R8.forms_eq_valuation_forms C

example (C D : SmoothCurve k) (e : C.field ≃ₐ[k] D.field) : C.genus = D.genus :=
  W11R8.smooth_genus_equiv C D e

example (C : SmoothCurve k) :
    ∃ e : Place C.field ≃ {p : C.X // IsDiscreteValuationRing (C.X.presheaf.stalk p)},
      ∀ v, SmoothCurve.localRing (e v).1 = v.1.valuationSubring.toSubring :=
  W11R8.places_equiv_dvr_points C

example (C : SmoothCurve k) (g : ℕ) :
    Genus C.field g ↔ ∃ N : ℤ,
      ∀ D : {p : C.X // IsDiscreteValuationRing (C.X.presheaf.stalk p)} →₀ ℤ, N ≤ D.degree →
        (Module.finrank k (Submodule.span k
          {f : C.field | ∀ p, (W11R8.stalkPlace C p).1 f ≤ WithZero.exp (D p)}) : ℤ) + g =
          D.degree + 1 :=
  W11R8.valuationGenus_iff_dvr_divisors C g

example {g : ℕ} : Genus (RatFunc k) g → g = 0 := W11R8.rational_genus_eq_zero

example : ¬ HasLargeHeight (X (1 : Fin 2) : MvPolynomial (Fin 2) k) :=
  W11R8.horizontal_line_not_large

example : Irreducible (X (1 : Fin 2) : MvPolynomial (Fin 2) k) ∧
    ∃ t u : RatFunc k, Transcendental k t ∧ k⟮t,u⟯ = ⊤ ∧
      aeval ![t,u] (X (1 : Fin 2) : MvPolynomial (Fin 2) k) = 0 := by
  refine ⟨MvPolynomial.X_prime.irreducible, RatFunc.X, 0, RatFunc.transcendental_X, ?_, by simp⟩
  rw [← Set.singleton_union, adjoin_union]
  exact top_unique ((RatFunc.adjoin_X (K := k)).ge.trans le_sup_left)

open Lean Elab Command Meta in
run_cmd do
  let env := (← getEnv).setExporting false
  let some idx := env.getModuleIdx? `DirectArrow_W11_R8_Unconditional_Complete
    | throwError "missing candidate"
  let names := env.header.moduleData[idx.toNat]!.constNames
  liftTermElabM do
    let arrow ← Term.elabType (← `(MordellPlaneCurves.Statement → EffectiveMordell.Statement))
    let genus ← Term.elabType (← `(SmoothCurve.PlaneGenus))
    let height ← Term.elabType (← `(MordellPlaneCurves.Statement ↔ CurveHeights.Plane))
    let mut heightMatch := false
    for n in names do
      let some ci := env.checked.get.find? n | throwError "missing stored constant {n}"
      withNewMCtxDepth do
        if ← isDefEq ci.type arrow then throwError "found a proof of the literal arrow at {n}"
        if ← isDefEq ci.type genus then throwError "found a proof of PlaneGenus at {n}"
      if n == `W11R8.mordellPlaneCurves_iff_plane then
        heightMatch ← isDefEq ci.type height
    unless heightMatch do throwError "positive type control failed"
    IO.println s!"Scanned {names.size} owned declarations. Literal arrow 0, bare PlaneGenus 0, height control 1."
end FreshR8
```

</details>
