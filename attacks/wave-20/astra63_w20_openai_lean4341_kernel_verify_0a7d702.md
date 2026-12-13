# Wave 20 · Direct archive ERH and the other Lean 4.34.1 checks

**Kernel result.** Lean accepted `direct_erh : ExtendedRiemannHypothesis.Statement` after importing the unmodified archive file. Its type is definitionally equal to the type of the archive theorem. Its proof uses only `propext`, `Classical.choice` and `Quot.sound`. Replaying the 135,920 declarations reachable from the seven ERH queries in a fresh kernel environment succeeded. **Gate C: 0/6** pending coordinator review.

**PARTIAL · 5/7 external builds verified.** Both ERH modules, both ABC modules and Vojta passed. Both bridges and the separate cghart port passed. The Spot service reclaimed the builder during external Zilber–Pink. Schanuel was queued. Neither has a completion receipt. Section 2 records their exact status.

Only `direct_erh` matched an archive type among the 29 tested theorems. In particular, the cghart port proves conditional and component results. The external effective ABC theorem yields a valid inequality in the archive vocabulary with a strictly larger multiplier. A separate Lean equivalence identifies the exact bound still needed for the archive multiplier.

## 1. LOAD-BEARING PROVED

### 1.1 Direct consumer [theorem | kernel_verified | universal]

For every `F : Type` with `[Field F] [NumberField F]`, there exists `Z : ℂ → ℂ` differentiable on all of ℂ, equal to `(s - 1) * NumberField.dedekindZeta F s` for every `s.re > 1`. Every zero with `0 < s.re` satisfies `s.re = 1 / 2`. This is the literal definition in `ExtendedRiemannHypothesis.lean:8–12`. The archive theorem at line 14 carries a placeholder. It was used as a positive control and its **type** was read for comparison. No placeholder proof enters the successful proof closure.

The pinned `Main.lean:14–21` supplies the entire witness, nonvanishing at one, agreement on the right half-plane and the implication on the open strip. The extra argument treats every point with real part at least one. At one use the explicit nonzero value. Elsewhere apply the trivial character in `Primes/Hecke.lean:215–223` and rewrite via `Zeta/Trivial.lean:69–75`, using the assembled L-theory instance. The projected order is zero. The projection also kills infinity, so `DedekindZeta.lean:74–85` matters. Finiteness first removes that branch. A zero would then give positive order, contradicting order zero. The strip theorem alone gave a negative type comparison.

The title of the other ERH theorem is easy to misread. In `FormalConjectures.lean:227–228,245–247` it applies to every K in any universe, every function satisfying `IsDedekindZeta K Z`, and every **open-strip** zero. It does not supply this archive's existential witness and full half-plane clause as its type. The GRH result at lines 179–182 covers every nonzero modulus, primitive Dirichlet character and zero outside the specified integer trivial-zero set. The ordinary RH result in `Main.lean` has type `_root_.RiemannHypothesis`. For every number field and Hecke character, a choice of Euler factors works for every finite omission, with strip analyticity and regularity off the critical line. The Artin result quantifies over Galois extensions of number fields and finite-dimensional complex representations. Its regularity clause is weaker than the Hecke analyticity clause.

The copied-definition consumer at `350a94cd751a0e71e9fb00e72c83886dcd5b0ed2`, blob `a7323c94f8805ecd29434251d5a3ad01ee6c15db`, was compiled byte for byte. The direct consumer ran in a different import environment. It keeps the proof text, removes the copied definition and namespace wrapper, imports the archive module and FormalConjectures, and names the new theorem at the root. The verifier's `--direct-source` reproduces those bytes. Both bridge builds emitted a letI style warning and an if_neg deprecation. The original remains unchanged.

```lean
import Mathlib
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Hecke
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory

import ExtendedRiemannHypothesis
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

set_option autoImplicit false
set_option relaxedAutoImplicit false

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith

/-- The public boundary residue vanishes away from one.
    Finiteness of the order is needed before using the integer projection. -/
private theorem edge (F : Type) [Field F] [NumberField F]
    {g : ℂ → ℂ} (hc : IsContinuation F g) {s : ℂ} (hs : 1 ≤ s.re) :
    g s ≠ 0 := by
  classical
  letI : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory.{0}
  by_cases h1 : s = 1
  · subst s
    exact hc.one_ne_zero
  have hr := Primes.hecke_residue (1 : CFT.Hecke F) (s := s) hs
  have hif : ¬ (s = 1 ∧ (1 : CFT.Hecke F) = 1) := fun h => h1 h.1
  rw [← hc.meromorphicZeta_eq_L, if_neg hif] at hr
  have hcast : ((meromorphicOrderAt (meromorphicZeta g) s).untop₀ : ℂ) = 0 :=
    neg_eq_zero.mp hr
  have hz : (meromorphicOrderAt (meromorphicZeta g) s).untop₀ = 0 := by
    exact_mod_cast hcast
  have ho : meromorphicOrderAt (meromorphicZeta g) s = 0 := by
    exact (WithTop.untop₀_eq_zero.mp hz).resolve_right (hc.order_ne_top s)
  intro h
  exact (ne_of_gt (hc.order_pos_iff.mpr h)) ho

theorem direct_erh : ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨g, hg, h1, heq, hstrip⟩ := dedekindZeta_criticalLine F
  refine ⟨g, hg, heq, ?_⟩
  intro s hs hz
  by_cases h : s.re < 1
  · exact hstrip s hs h hz
  exact False.elim (edge F (g := g) ⟨hg, h1, heq⟩ (s := s) (le_of_not_gt h) hz)

#print axioms direct_erh
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis
#print axioms OAI.NumberTheory.GRH.generalized_riemann_hypothesis
#print axioms OAI.NumberTheory.ERH.extended_riemann_hypothesis
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction
```

### 1.2 Custody and definition [theorem | independent_audit | instance]

The local reference is `7efd5b857201920bea363b1d218e09be281ae8ed`, statements tree `8c3d5478ea29beb686fda26c93088e09b2f1e045`. All 41 distinct regular Lean members, 314,896 bytes, matched the checkout and the pinned Git blobs. Both builder extractions matched independently. The 346,624-byte TAR was read only. All 41 source files compiled without editing out their placeholders. Its contents supply **no toolchain or Mathlib manifest**. The reproducible baseline is the independent project pin in `tools/lean_4341_toolkit.py:415`, corroborated by the Mathlib release tag and the checked-out dependency.

| Input or generated consumer | SHA-256 |
|---|---|
| `TAR` | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| `ERHBridge.lean at 350a94c` | `cd5d3d91ce6e4694ca2a26a21827785298eb39e2f453de3da173d0cb8ab8a9bb` |
| `DirectArchive_ERH_Bridge.lean` | `9a12d5fc44c69a59e5ac7569c0e98bd91d24ce9a3b86fd5d9a9bcf958e1ac477` |
| `ABCMatchV2.lean` | `6722adec42d3978ccb5b1bc1dc61f5f0679dc02bd7f07b85b2d5c2c42db0b0dd` |
| `DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean` | `31a0cc75331cb05ee8a9d2b529fd043acbb55cdeb4e58e65e0919a6b3f30535a` |
| `DirectArrow_W20_ZP_OrbitPort_cghart.lean` | `f50780c563666dbb5761d75e76158200e605fb0079eef80af9006836cefe5699` |
| `ExtendedRiemannHypothesis.lean` | `babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f` |
| `AbcInequalityRationals.lean` | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` |
| `AbcInequalityFields.lean` | `6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9` |
| `AbcInequalityRelative.lean` | `1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185` |
| `VojtaConjecture.lean` | `85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd` |
| `ZilberPinkConjecture.lean` | `5f195ecbe9696f46b7e5f3d3a29296116d61c6ecaa4e0591ff724a464e274749` |
| `ZilberPinkHeights.lean` | `0afd981ec05554a46e72ee968bbe6fb37c12c1820c3668d79bf3634ffbb1bf66` |
| `SkolemProblem.lean` | `5f819c7d08826e7ef3391ecaaf0547d56b1f05c4b093e170213f497bba86a19b` |
| `SzpiroConjectureSharp.lean` | `b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9` |
| `lean-toolchain` | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |
| `lake-manifest.json` | `b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168` |
| `lakefile.lean` | `ee45fe3b2f1ecf8fbdb0513b00fc6ed9195a612db9327cd76fc9b792de63190f` |
| `patches/README.md` | `6d2020cdb49a99331391ea3331bd817a8b31fad33e5be4555247c9f1194542e2` |
| `Mathlib NumberField/DedekindZeta.lean` | `c8c41167ef70155facaea65575cf4544e4107bc212580edba8a7b26680a0777e` |

The sparse `openai/math` checkout contained `lean/` and `history.md` at `0a7d702ba75db81ba09de7600adeefcd637588c1`. The Lean tree is `3c4f656aec8dc5163e2d477d5c5267c50b92ab56`. The unmodified manifest, its 59 resolved Git HEADs, the Mathlib checkout and `v4.34.1` tag agree where applicable. Mathlib is `d13f23b723b8a846827a245b89c10fc7d3f11612`. Its `Mathlib/NumberTheory/NumberField/DedekindZeta.lean:49–50` has Git blob `fbb43cd6ade0c80a65da6c671ca3297a4cdee7da`. Its source equals that blob. The same Mathlib artifacts are used on both sides. A separate `rfl` proof checked the following equality in the archive environment.

```lean
theorem zeta_body (F : Type) [Field F] [NumberField F] (s : ℂ) :
    NumberField.dedekindZeta F s =
      LSeries (fun n ↦ Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n}) s := rfl
```

### 1.3 Measured executions [theorem | independent_audit | instance]

Lean 4.34.1 release commit `5045d0056413266e57c625dcd7c365b10e377c52`, Lake 5.0.0-src+5045d00. The map limit was raised to 2,097,152. The pinned manifest was retained and `lake exe cache get` decompressed 8,908 files in 54.868337725 s, exit 0. Only Mathlib and its prerequisites came from that cache. Each row below is a distinct timed child process. Durations come from monotonic nanoseconds, including process startup. Builds reuse earlier dependency outputs in the displayed order. The port has an independent archive extraction and import path with only its support module, the archive and Mathlib stack.

| lake build target | Built OAI modules this call | Wall seconds | Exit | Raw log SHA-256 |
|---|---|---|---|---|
| `OAI.NumberTheory.ExtendedRiemannHypothesis.Main` | 1080 | 541.176231683 | 0 | `78e67c27dba3cc14972290087e27664d59406057d3ff5428380b063864ec99f5` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures` | 1 | 17.879159451 | 0 | `9bcd33e93ba2280c599c700ce17878b1e57ebd62cb39e863ab654daed93d6bf1` |
| `OAI.NumberTheory.ABC.Effective.Main` | 317 | 127.280109192 | 0 | `31aa1be899c0f91c17160ba33645b4f8f56b000abda428e71a753667515f09c2` |
| `OAI.NumberTheory.ABC.Main` | 16 | 25.510998281 | 0 | `548aa9234fcd7c002199d372a044d726db9c2ca07011c716cd1645c1638e80c3` |
| `OAI.NumberTheory.Vojta.Main` | 803 | 598.904761458 | 0 | `c6a74328134b76ca3e4e0f6b72107290fad714f5f986058328eb0100e70d0b8f` |

| Compile, query or replay | Wall seconds | Exit | Raw log SHA-256 |
|---|---|---|---|
| Archive ERH | 5.165153950 | 0 | `968076cf9d6ce7e0df229e67b72ce0fbcd84d29fcd65dfb7e956080ba4851f2b` |
| Pinned ERHBridge | 4.161993730 | 0 | `1bbfc95d77233f063a44576710a9064e8a69f9614e6d196d7edfad8f96f32a3f` |
| leanchecker ERHBridge | 3.686428227 | 0 | `3bc15fa65b4e1614e4b329d675bde6a8b6fed47c4e6d7eeeb02f17906d5bee17` |
| DirectArchive_ERH_Bridge | 6.006190146 | 0 | `b39fd7d9b23592dc12eb5c915125fc27d396a25a3fda2d0bb07e2319a1c1989f` |
| leanchecker direct | 6.338213138 | 0 | `df7711989f7ea10d9305d1878ba580961c883dafc22cf9c0dcb34445b916ce8b` |
| Zeta rfl and stub controls | 3.429892014 | 0 | `1def74cbd4f3c6aa6cea032e98e2ebac85e4d91b7a79321d5a3e54df5a4dcbd6` |
| Twist origin check | 3.879950991 | 0 | `95ffb34a60dd1a9dc6e298ea1b8f389bec6446e63fc8743f538a73a08d52302f` |
| Effective ABC queries | 4.683465007 | 0 | `069c9f08f515e8cedd704b0721b76acc4abe09cd6481ce5403e2fd40dfc141dc` |
| ABC queries | 4.136003143 | 0 | `9d9bda0a8935ff6b0c2a80f6e5d5a6284ef24ff91b9f38a89d12a6b56fbb22f4` |
| ABCMatchV2 | 8.007984294 | 0 | `f818727a0346d4e2b8d72c41451381813fd287ae308630614689e9ad925f2bed` |
| leanchecker ABCMatchV2 | 7.494400478 | 0 | `ba60889771df62ad070ca7fe6fd85035a828f028f811eec07ed082e6537e6341` |
| ABC comparison dependency and module replay | 31.945841308 | 0 | `653f328dfa1144b26228a4ae6e2d28ec8c27fe4372043269661d9aa9fa668343` |
| Vojta queries | 4.680969001 | 0 | `090e44e69a045aebe024815b6833faf2c5326c8f70c1dec21e07568d850ba5bd` |
| Wave 8 support | 13.281218694 | 0 | `dcdb6666dd6e6f8d838c4ef329dea7543bcd93e46cf8199b71829e894348cecd` |
| Wave 20 cghart port | 21.384806325 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| PortAudit queries | 4.584126896 | 0 | `5fe67d104cdaf2b5cec79dc95071eaaa37abc6a27eb5efdcbd5c6411b491edd5` |
| leanchecker Wave 20 | 6.279314804 | 0 | `2ad4d0e19a0c808490b6b00e5371b053f936c4f47461f04a8674aff8bbeb3577` |
| Loaded ERH declaration inventory | 26.844539144 | 0 | `d2e5a4b356ba274d14eff7d7779c6ee134d3ddcb68b11f571b088dd0b53c608e` |

Both port sources and the port query consumer ran with `-DwarningAsError=true`. The port source has no print commands. Its clean compiler log is empty, hence the empty-string digest. The query consumer imported its actual compiled module. The measured support build emitted 83 axiom lists, all checked in the verifier. The earlier diagnostic attempts in §4 are separate from the successful runs.

### 1.4 Kernel comparisons [theorem | kernel_verified | finite_test]

For each of 41 archive modules the test first required the declared theorem type to be exactly its named `Statement` constant. It then took the private stored theorem types from `env.toKernelEnv` and called `Lean.Kernel.isDefEq` with empty local context for each cross-pair. Universe parameters of polymorphic candidates were specialized to level zero to compare with these small archive universes. A kernel exception is a test failure. No theorem proof terms are compared by proof irrelevance. Of 1,189 calls **one** returned true. A false result concerns the given type, leaving implications and alternate proofs open.

| Query group | Pairs | True | Wall seconds | Exit | Raw comparison SHA-256 |
|---|---|---|---|---|---|
| direct | 287 | 1 | 9.159008473 | 0 | `3dc08b625d201fa39ceb245f0faf070aa0c40fc7ac60d0f6eef69626d3158cc8` |
| effective | 164 | 0 | 9.005664191 | 0 | `b6d7cd304deb7a369dcc575525cc2bc4341ca3fca7fa2629b3c13eac4ca51e4f` |
| abc | 123 | 0 | 8.187243701 | 0 | `2199bb30b09f049d0ad62cb1e1cdc9119e46355a7c3028254c2f046f8fce20cc` |
| vojta | 123 | 0 | 6.226277319 | 0 | `45431fd68675c421d6250766a6f3ab43fbc4f73304e23c5ce90b1afefb631d7a` |
| port | 492 | 0 | 8.010006874 | 0 | `6b766939c2ea00de563f65f44a6802b131070faa24515105e6962a8429ca0f07` |

In the direct audit the kernel returned this exact line.

```text
defeq direct_erh ExtendedRiemannHypothesis.statement true
```

The two ERH consumers ran separately because the copied theorem and the original placeholder have the same name. The copied `Statement` definition was byte-compared separately. Only the direct run establishes the import claim. The 41-way matrix also includes `ArtinHolomorphy` and `DedekindConjecture`. In particular `exists_artinLFunction` gives regularity off the critical line in the strip, which leaves possible poles on the line. Neither this result nor the zero-location statement supplies the archive's entire quotient identities.

### 1.5 Exact ABC interface [equivalence | kernel_verified | universal]

For every positive real δ and every positive coprime natural pair a,b with c=a+b, the effective theorem gives c ≤ cutoff(δ) rad(abc)^(1+δ). For 0 < η < 1/2 and log c at least the height threshold, the strict inequality is (1−η) log c < log rad(abc). For each positive rational δ=p/q the search theorem supplies a computable nonempty list of exactly the admissible maximizing pairs. Every such pair lies strictly below the cutoff in a+b. The ratio at or beyond the cutoff is strictly smaller than at (1,1). These are the three queries in `ABC/Effective/Main.lean:24–58`. The finite search depends on δ.

Write δₙ = 1/(n+1) for all natural n, including zero. For every natural m the archive radical is definitionally equal to the product over distinct prime factors in `ABC/Basic.lean:12`. Thus for all positive coprime a,b with a+b=c the archive's `NaturalInequalityAt` holds at δₙ with multiplier `cutoff δₙ`. The archive fixes `tower 3 (12*n+90)`, where tower starts at its argument and iterates x ↦ 2^x. Lean proved both of the following.

* For every n, `tower 3 (12*n+90) < cutoff (inc n)`. Indeed η = δ/(1+2δ), w = 2^⌈64000/η⌉, d = 2^(w^50), H = 2^(d^3) and the external cutoff is 3^H. Here 12n+90 ≤ 64000(n+3). Monotonicity through the three powers and H < 3^H give the strict comparison without expanding the numbers.
* The **whole** archive rationals statement is equivalent to `∀ n : ℕ, optimum (inc n) ≤ (tower 3 (12*n+90) : ℕ)`. From the archive bound, leastness gives the inequality for the optimum. Conversely, membership of the optimum in the set of valid multipliers and nonnegativity of the power give the archive inequality. This uses the actual least-multiplier theorem in `ABC/Effective/Main.lean`. The verifier's `--abc-source` reproduces the compiled four-lemma consumer.

The cutoff comparison leaves the optimum comparison unresolved. The qualitative `ABC.Main` statements at lines 46, 63 and 93 give an existential constant or finiteness for positive real increments. The fields statement requires simultaneously the all-degree, fixed-degree and bounded-degree discriminant forms. The relative statement requires the extension-degree form and both global slopes. The quantified field terms and constants are absent from the rational conclusions.

### 1.6 Vojta and the cghart port [theorem | independent_audit | class]

* **Vojta.** `Vojta/Main.lean:45–55` quantifies over a number field, a smooth proper integral scheme, a normal-crossings ideal, a big line bundle, a counting model, degree bound r ≥ 1 and ε > 0. A proper closed exceptional set contains the boundary. For every admissible pair of Weil heights there is C bounding the log-canonical height by normalized log discriminant plus truncated count plus ε times the big height plus C off that set in degree ≤ r. The archive's `VojtaConjecture.lean:334–359,375–388` requires a joint explicit modulus and exceptional-set construction with particular three- and five-fold towers, and both bounded- and unbounded-degree clauses for its own variety and local-height data. The other two external results address a general-type open height bound and finiteness. None of these stored types is definitionally equal to the archive conjunction.
* **Port.** [implication | kernel_verified | class] `DirectArrow_W20_ZP_OrbitPort_cghart.lean:974–1020,1773–1953` discharges the pure point-orbit property under `ModelHeights` and the mixed closed-hull clause unconditionally under the stated period and arithmetic hypotheses. For every admissible pure datum the final pure implication needs **three inputs** overall. These are `ZilberPinkHeights.Statement`, special sets being subvarieties, and greatest chain length equalling complex dimension. The last two are the two geometric clauses in the name. For every admissible mixed datum the six remaining clauses concern point hulls, special subvarieties, greatest chain length with the unipotent correction, least special containers, optimal finiteness and atypical finiteness. These yield respectively the first and second conjuncts of the archive on their stated premises. They leave the two effective conjuncts separate.

### 1.7 Import, patch and kernel audits [theorem | independent_audit | instance]

A separate Lean driver used `Lean.parseImports'` on every reachable source header and resolved module names with the package and toolchain source paths. The union has 26,490 modules, including 15,225 OAI sources. The per-root SHA-256 binds the sorted module map to each owner, file SHA-256 and ordered import list. On the builder the scan compared non-toolchain source contents with the pinned Git blobs. The compiled ERH inventory and the parsed ERH graph agreed on the set of imported modules. A source graph for an unfinished target conveys no build result.

| Root | Modules | OAI | Source graph SHA-256 |
|---|---|---|---|
| erh | 12345 | 1080 | `6ba29ac4d533b40d82b508e60129ee13f7a0ef3aabeaf5da6686ad478bed85b1` |
| formal | 12346 | 1081 | `05ebfd40336707a46966270acf0142f456b2d7537c0cb07cd42510166909cfac` |
| effective | 11834 | 569 | `41f294da8f0dafadc35d05b01e70c9864cca62fb51734cb6f5bc73190f944037` |
| abc | 6110 | 507 | `50c24fc0e486b48c3694ee80578d2e6237c788181c9614cc00689cd5960626f4` |
| vojta | 7684 | 1266 | `85adcbd71c7ae5ca0b6919bef029b714cc3075835d4254360e60850bbd9814f0` |
| zp | 25073 | 13808 | `62a6bd97a870316f8eb54c2591de78b39510f2cadb2485be2e12ad77b411abc6` |
| schanuel | 17249 | 5984 | `9740ba70e4b5b2f2f7b04a51ae7bfdc5900d241aaa53f2c072084b62930ba315` |

| Pinned source root | File SHA-256 | Status |
|---|---|---|
| erh | `9fcbdf5ebefc2b3849913cb93220111d56baeba4327edfbb77da23c555aebad5` | built |
| formal | `9eca27cc991c58d9c2209d55107703ffbc1cf7b3ab8732252624ca6dc91b7ec0` | built |
| effective | `f96b17afb1865ee2e3dc53ae407da2210eaba88586c6366625cbc790be47958c` | built |
| abc | `0a3ea6207427faa73d7a11b4b4a56e72d818c62336975290b7a1f26b3c25926b` | built |
| vojta | `0b3d3687dddf4c5d506763cf2104154dab01bd68b9ef8382e338bb24972bccaa` | built |
| zp | `32e267253319e874f84caa7b335f2850938a88c9974363ebd3d073f1302bb704` | interrupted |
| schanuel | `3ff1255027c70295a9534c0edc47a6a2547fd9a70cb2c01d654829645f5fc1aa` | queued-unobserved |

Raw source hits include comments and metaprogramming. In the ERH OAI sources, seven `axiom`, eight `axioms` and five `admit` hits are prose. No raw OAI hits for `sorry`, `sorryAx`, `unsafe`, `implemented_by`, `native_decide`, `ofReduceBool` or `trustCompiler` were found. The checked syntax includes `Primes/Round/Numerics.lean:49` (log rewrites and linear arithmetic), `Resonance/Geometry/Tactic.lean:26` (a tactic expansion), and `Transcendence/Shared/GenericPoint.lean:318–335` (eventuality elaboration). The Lake configuration separately uses `unsafe env.evalConstCheck` in its dependency patch setup. That is build code outside the theorem imports.

**Flags in the complete ERH import environment.** The following are actual stored declarations and registration counts, including infrastructure. Partial definitions are counted separately. All 129 partial OAI entries end in `._unsafe_rec`. None was reached by the proof walk.

| Owner | Modules | Axioms | Unsafe | Partial | implemented_by |
|---|---|---|---|---|---|
| LeanSearchClient | 4 | 0 | 0 | 0 | 0 |
| OAI | 1080 | 0 | 0 | 129 | 0 |
| Qq | 14 | 0 | 2 | 37 | 2 |
| aesop | 132 | 0 | 120 | 63 | 15 |
| batteries | 192 | 0 | 50 | 263 | 11 |
| importGraph | 10 | 0 | 0 | 3 | 0 |
| mathlib | 8530 | 0 | 70 | 1058 | 31 |
| plausible | 13 | 0 | 2 | 11 | 2 |
| proofwidgets | 13 | 0 | 5 | 8 | 5 |
| toolchain | 2357 | 15 | 531 | 3017 | 329 |

The verifier's `--flags` output gives all 780 unsafe names, all 395 implementation registrations with their targets, all 15 axiom names and the 129 OAI partials, one row per flag with the originating module. Some constants have more than one flag. All 15 ambient axiom declarations belong to `Init.Prelude` or `Init.Core`. Their names are `lcAny`, `lcVoid`, `sorryAx`, `lcErased`, `Classical.choice`, `isScalarObj`, `lcUnreachable`, `lcProof`, `Quot.lcInv`, `lcCast`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `propext`, `Lean.trustCompiler`. Thus a literal demand for zero unsafe entries, compiler-trust primitives or implementation overrides **anywhere in the import environment** fails. The dependency test separately checks what the proof actually uses.

**Reachable implementation overrides.** The attribute check detects `Array.foldlM` as a positive control. The following registrations are visible on logical constants. The compiler targets are listed to flag them explicitly. Private stored types and values were traversed independently of those implementations and of Lean's precomputed axiom summaries.

| Logical constant | Compiler target | Query groups |
|---|---|---|
| `Lean.Name.anonymous` | `Lean.Name.anonymous._override` | all |
| `Lean.Name.str` | `Lean.Name.str._override` | all |
| `Lean.Name.num` | `Lean.Name.num._override` | all |
| `Nat.repr` | `Nat.reprFast` | all |
| `List.attachWith` | `_private.Init.Data.List.Attach.0.List.attachWithImpl` | all |
| `Array.foldlM` | `Array.foldlMUnsafe` | all |

A separate Lean driver imported private data at trust level zero without extension initialization. It collected the union for each query group by walking types, bodies including opaque values, inductive families and constructors. It rejected unsafe or partial entries, unapproved axiom names, compiler reductions and unreviewed `.statement` dependencies. Kernel replay into an empty environment used `Lean.Kernel.Environment.replay` on the indicated reachable unions. It checked that each root was present afterwards. Lean's `Replay.lean` skips unsafe and partial constants by design, so the preceding explicit rejection step is essential. Constructors and recursors are checked against the kernel-generated ones. The separate attribute pass read the elaborated environment. The stored counts concern OAI modules and the selected bridges, or the two local port files. The closure counts include dependencies of every origin. The terms in a union overlap, so the counts cannot be added.

| Group | Modules | Constants | Theorems | Partial | Reachable | Audit | Wall seconds | Exit |
|---|---|---|---|---|---|---|---|---|
| written | 1081 | 37800 | 25060 | 129 | 129226 | walk | 25.109966630 | 0 |
| direct | 1082 | 37815 | 25072 | 129 | 135920 | fresh | 531.060969937 | 0 |
| effective | 569 | 24348 | 15196 | 92 | 102349 | fresh | 369.539301462 | 0 |
| abc | 507 | 20400 | 13825 | 32 | 100427 | fresh | 359.297689834 | 0 |
| vojta | 1266 | 61308 | 43284 | 37 | 154985 | fresh | 920.043857477 | 0 |
| port | 2 | 525 | 499 | 0 | 61798 | fresh | 106.049706841 | 0 |

The selected groups have zero stored unsafe constants, zero implementation overrides, zero axiom declarations and zero direct references to the flagged axiom primitives. Each reachable union has exactly the three allowed axioms and zero unsafe or partial entries. The two reviewed internal suffixes are described in §4. The walk checks dependencies without repeating a full replay for the independently compiled copied bridge. The auxiliary ABC comparison separately passed a 102,257-declaration walk and replay of its own module in the imported context. That last check has narrower scope than replay from an empty kernel. The direct and copied consumers and the port also have individual `leanchecker -v` receipts. All checks use the same Lean release. This is a kernel result for the specified formal statements and binaries, with no claim of a second kernel implementation.

**All dependency patches.** The 27 patches total 7,662,414 bytes and touch 760 file entries. Each patch passed forward application checks against its pinned dependency and reverse checks after application. The audit scanned the full patches and effective text diffs against HEAD. This matters for 31 binary-encoded AINTLIB entries. The three extra AINTLIB matches are two occurrences of “admit” and one of “axioms” in prose. Other added-token hits concern “partial” or “syntax”. Deleted text includes axioms and placeholders. No patch names Mathlib as its owner. No patched owner occurs in any of the seven source graphs. This containment and the independent zeta definition check are the basis for the definition verdict. No claim is made that unrelated packages preserve every theorem.

| Patch under lean/patches | Files | Binary | SHA-256 |
|---|---|---|---|
| `AINTLIB-lean4341.patch` | 158 | 31 | `076bee4cee068ad938e611d266bb32f7f1798189336087e88c08c8b3ac58dff1` |
| `AbsorptionCutoff-lean4341.patch` | 4 | 0 | `8b35104dc12f807f594f7a61f7a183d967edcd0e601c7172e0e851e4c3adb3ba` |
| `ClassFieldTheory-lean4341.patch` | 80 | 0 | `0275686e2febd9c14523a94cbfae105e6cf30997ed0b2a1ea28c84d0d0c12ba5` |
| `HexBareiss-lean4341.patch` | 1 | 0 | `7e9c0b9822d0b5c3cfa6742ef446839c09809d0fdd469f03bda96939c096273e` |
| `PrimeNumberTheoremAnd-lean4341.patch` | 55 | 0 | `0890432340c0025973bcfe070b634355fa366cc831595f68526e4c73c8903d82` |
| `SphereEversion-lean4341.patch` | 2 | 0 | `5c7c8dba85e4636ed2fec14a5765e937f2b1c428eadb12168645b9d2c0046098` |
| `StrongPNT-lean4341.patch` | 10 | 0 | `2cac5cbef22987314f9293bebcf243d0a3341caaf0227925d1f8d4c31be924d7` |
| `Zeta3Irrational-lean4341.patch` | 11 | 0 | `169eb72e9d12740688467a0e6abf63923a60ec5f7ce8f49ca4b3684a22418901` |
| `belyi-lean4341.patch` | 15 | 0 | `f54c2e211464c0f8194ce63a80a6562489f23f688b1c233efe3c2debfc1b9f66` |
| `carleson-lean4341.patch` | 29 | 0 | `8aa67adaeb6ef56967aa78c47a6c743f03ac72c125f503219a72dee5be23168c` |
| `complexitylib-lean4341.patch` | 3 | 0 | `02d9667106cb1e5f249da125c80bc95c78b83c12f38119f248fd88572a2e553b` |
| `cslib-lean4341.patch` | 1 | 0 | `724336f4446abe3a625febbf839ec6768b4d86cffeb1e0c05fdb4ad57abdb689` |
| `elliptic-curves-lean4341.patch` | 22 | 0 | `69e6575dae5797d43242694dc737b400b3e1e8fcb854094fead2a204a1f58632` |
| `fixed-point-theorems-lean4341.patch` | 7 | 0 | `d70872e41e80b25191538d1659c4aa3a001349b5bd16f806c9e3833a502516e5` |
| `formal-schemes-lean4341.patch` | 5 | 0 | `5376716aa94fe0c6907570d650dd6604f170687c218cea7028d09b9f95877cea` |
| `genl-lean4341.patch` | 3 | 0 | `3a9edd7dd539e98f81145a3b6cc980c9d62a821b7d41e2591f9aa5c557a7b6fa` |
| `gromov-lean4341.patch` | 63 | 0 | `26a1924bef774183a2e0865f144b782dc1f78eb0246993a31a5d63193b7781bb` |
| `heights-lean4341.patch` | 17 | 0 | `bd3b58a301df273a199d9a0fe486b25d194df176afe32583289d42b64ab583a3` |
| `iut-lean4341.patch` | 29 | 0 | `610ef069f7de5a5d500ead287287b60f193269ea4ddc0011101a9c7c98356dd4` |
| `lemmata-lean4341.patch` | 21 | 0 | `03c3d26c90116e66b41d7ba0141b7792c80ae24eb23109adbcde80a42263c051` |
| `oka-lean4341.patch` | 87 | 0 | `02995b860e7d566a10adc3488439d38abc06dcb317ae4576d504c71c921816e7` |
| `orbicurve-cores-lean4341.patch` | 26 | 0 | `4376110b9b7c823057cda21479a45de688c5138c81e5d4f1c050b632f168b93d` |
| `pi1-lean4341.patch` | 19 | 0 | `816e0d8123d5622c5b3415675638053ae31126a829e4f21d96f7af28db292f5f` |
| `rellich-kondrachov-lean4341.patch` | 15 | 0 | `0c121d8517dfeadc93ef24fe2deb56beec7cb3998e2552dee8f61c780b1408c8` |
| `schoenflies-lean-lean4341.patch` | 68 | 0 | `4cbc255a2be785e6b617ecd61cdaf67e6d236d65a87f284380f2713670c8e350` |
| `tate-curves-theta-lean4341.patch` | 3 | 0 | `885a19a0dc2d004aaece1987e2b7d2ff4745aef8881cbc53971a852cc5644c3f` |
| `tempered-fundamental-groups-lean4341.patch` | 6 | 0 | `f2e51b5f38459f11515c21801c92c39de85a8feb5f2b490ebbe07a93511a8860` |

### 1.8 Verbatim Lean output

Newlines inside axiom lists are preserved. The first line below uses the copied declaration in isolation. The similarly named archive declaration appears only among the controls. The verifier stores all 126 print receipts including the 83 incidental Wave 8 printouts. The 119 non-placeholder queries have only permitted axioms. The seven archive controls deliberately include `sorryAx`. Compiler warnings and timing records are separate from the verbatim print blocks.

#### Copied bridge

```text
'ExtendedRiemannHypothesis.statement' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### Direct archive and the six external ERH declarations

```text
'direct_erh' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.GRH.generalized_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ERH.extended_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### Internal theorem reviewed for the suffix check

```text
'OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist.statement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### Effective ABC

```text
'OAI.NumberTheory.ABC.Effective.explicit_abc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ABC.Effective.log_radical_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ABC.Effective.computable_optimal_search' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ABC.Effective.effective_abc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### Qualitative ABC

```text
'OAI.NumberTheory.ABC.abc' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ABC.abc.variants.lt_constant_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ABC.abc.variants.quality' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### ABC comparison

```text
'ArchiveComparison.radical_identical' depends on axioms: [propext, Classical.choice, Quot.sound]
'ArchiveComparison.archive_with_external_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound]
'ArchiveComparison.exact_remaining_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ArchiveComparison.strict_multiplier_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### Vojta

```text
'OAI.NumberTheory.Vojta.truncated_height_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.Vojta.height_bound_on_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.Vojta.strong_bombieri_lang' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### Wave 20 cghart consumer

```text
'DirectArrowW20ZPOrbit.exists_isFrame_of_mem_hermitianDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectArrowW20ZPOrbit.closed_arithmeticAction_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectArrowW20ZPOrbit.isForm_cosetProd' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectArrowW20ZPOrbit.orbit_subvariety_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectArrowW20ZPOrbit.orbit_subvariety_of_separating_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectArrowW20ZPOrbit.pure_orbit_subvariety_of_modelHeights' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectArrowW20ZPOrbit.pure_wellDefined_of_two_clauses' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectArrowW20ZPOrbit.pure_zilberPink_of_two_clauses' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectArrowW20ZPOrbit.mixedShimura_exists_isFrame_of_mem_hermitianDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DirectArrowW20ZPOrbit.mixedShimura_hull_eq_self_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectArrowW20ZPOrbit.mixed_closed_hull_clause' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectArrowW20ZPOrbit.mixed_zilberPink_of_six_clauses' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### Zeta definition and intentional archive controls

```text
'zeta_body' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExtendedRiemannHypothesis.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AbcInequalityRationals.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AbcInequalityFields.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AbcInequalityRelative.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'VojtaConjecture.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'ZilberPinkConjecture.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'ZilberPinkHeights.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

### 1.9 Receipt verification and adversarial controls [theorem | independent_audit | finite_test]

The standard-library checker `attacks/checks/astra63_w20_openai_lean4341_kernel_verify_check.py` verifies the local TAR, every checkout member and Git blob, both local port files, the historical bridge, generated direct and ABC sources, graph and patch pins, statuses, exact comparison matrices, wrapped print lists, audit transcripts, failure separation and document seals. For a separate kernel run, `--runs` lists the normalized Lean argument vectors, including the exact root names and comparison partners. `--driver NAME` emits any of the original test sources. Use the recorded toolchain and an import path selecting the corresponding archive extraction, compiled consumer and pinned library. The copied bridge must be isolated from the original archive namespace. The switch `--driver AuditV2` emits the actual fresh ERH replay driver, and `--driver Matrix` emits the all-archive type comparison driver. The combined observation SHA-256 is `1932a00d869abdd5861e531fb442c7ac21447965945305161a262c88fcf84b72`.

The build checkpoint covers 86 successful jobs. It was collected before the service interruption, after checking the original log bytes against their timing records. The later checkpoint preserved all 23 test drivers, 12 invocation vectors, warning prefixes and 1,319 flag rows. Both snapshots were reconstructed byte for byte. The checker recomputes the print, warning, replay and comparison hashes from the saved transcripts or exact expected matrix. It binds the remaining build and object hashes to the original snapshots. Full raw build logs, compiled objects and the cache are unavailable for a new live check. The receipts record an execution. They cannot replace a fresh kernel run or an independent signature.

`--public` re-fetched 39 pinned Git files (7,776,839 bytes) and checked their SHA-256 values. These include all 27 patches, patch README, manifest, build file, toolchain pin, all seven source roots and the Mathlib definition. It verified the 59 pinned dependency revisions, file counts, binary entries and token counts for added and removed lines, including the plain unified HexBareiss diff. This second source check does not rerun the patch applications. `--require-complete` must exit 2 in this state. The default exit 0 means the recorded evidence passed verification, with two requested builds unresolved.

| Checkpoint or filtered read-only service response | SHA-256 |
|---|---|
| combo | `3b6d12fb30b3693b276ff43939962a48d8153d3eafa5a119e3ae0446011b7605` |
| support2 | `643198030777f353bcf5079eeb6df556a5859c08a64e73ca1f437ac1dcfdd6d9` |
| spot-readonly | `6a776d2fee15bcacf3e32459ada1d46bc96b3d7f31f31ad152dc01be5dd28b2c` |
| termination-sanitized | `597f12ced543e9b8acef3be5f437531ab63fae80d7356b8aa2c04ebd5c80336d` |
| volume-readonly | `37517e5f3dc66819f61f5a7bb8ace1921282415f10551d2defa5c3eb0985b570` |


**54/54 planted changes rejected, zero survivors.** Every listed case produced rejection. Mutations were made in memory only.

- source revision, manifest, Mathlib revision, Dedekind body, archive member, toolchain.
- copied bridge, direct file, cghart file, Wave 8 import, multiplier proof, dependency edge.
- binary patch, matrix false positive, direct match erased, build log, proof object, patch missing.
- injected patch, injected source, unreported registration, replay disabled, comparison bypass, hidden registration.
- interruption hidden, fabricated exit, invented timing, invented print, false build, spot cause changed.
- progress inflated, bad return, zero duration, failed log promoted, insert User.trust, insert sorryAx.
- insert Lean.ofReduceBool, insert Lean.trustCompiler, insert Lean.ofReduceNat, insert propext, control erased, wrong name.
- missing query, duplicate output, defeq reversal, missing replay, different union, hidden partial.
- changed attribute, stub use, tar byte changed, missing import, copied target, stub citation.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 Interrupted builds [theorem | unchecked | instance]

The one-time Spot request closed with `instance-terminated-no-capacity`. The service recorded `Server.SpotInstanceTermination` at 22:19:35 UTC on 12 December 2026. AWS initiated the termination. No termination command was issued by this verifier. The launch specification lists one 250 GiB volume with deletion on termination enabled. Its attachment no longer appeared in the read-only inventory. The compiled cache could not be retained. No replacement was launched.

* **Zilber–Pink** started at 19:11:14.575780 UTC. At 22:18:28 UTC, after over 11,233 seconds, the log contained 11,322 successful OAI build lines. The last observed line was `✔ [21041/21619] Built OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.SplitBasis (19s)`. There was no final exit, exact completed duration, query output or comparison receipt. The absence of reported errors up to that point is only a progress observation.
* **Schanuel** followed Zilber–Pink in the serial queue. No independent start, completed duration, exit, axiom list or comparison was observed. Its dependency graph shares 5,983 of 5,984 OAI sources with Zilber–Pink. This overlap does not establish a successful build.

The builder had 123 GiB of usable RAM. One dependency reached approximately 98 GiB of resident anonymous plus swapped memory. To manage paging, the run temporarily paused selected child processes, allocated 160 GiB of private swap on the same disk, enabled compressed swap, adjusted its pool limit (original 20%, briefly 14%, last 30%) and changed swappiness from 60 to 120. The largest worker was paused at the last observation. The last memory check showed zero out-of-memory kills. The interruption prevented manual swap deactivation and restoration of the temporary runtime settings. There is no running instance to service. No additional storage resource was provisioned.

**Source comparison only.** The two missing builds would cover three further theorem types and 123 archive pairs. Their prepared query and attribute files survive in the checker. A separately authorized builder would have to compile the pinned targets and run the consumers, body walks, attribute scans, kernel replays and matrices before either can be counted.

* **Effective Zilber–Pink.** `ZilberPink/EffectiveTheorems.lean:939–977` starts from a variety of type S and a special-set predicate satisfying `Mixed`. For each projective immersion it gives a computable bound in d on the sum of degrees of all optimal subvarieties for irreducible locally closed Y of degree at most d. The listing uses a form, connectedness, `CanonicalModel` and an immersion over algebraic numbers, and yields a computable function from formulas to lists. For every formula whose inverse image is locally closed, the output lists exactly the images of optima with defects and images of special closures, without repetition. Both source signatures include `SpecialSpec`. The archive has concrete period and frame data, pure and mixed actions and two effective bounds in `ZilberPinkConjecture.lean:310–313`. Its companion `ZilberPinkHeights.lean:392–395` requires model heights, any-model bounds and mixed models. The written signatures do not state the archive conjunction. The kernel comparison remains unobserved.
* **Schanuel.** `Transcendence/Schanuel.lean` quantifies over n : ℕ and ℚ-linearly independent z : Fin n → ℂ. It bounds the transcendence degree over ℚ of the field generated by z and its exponentials below by n, including the empty tuple. There is no corresponding file in the 41. The planned all-archive comparison has no receipt.

### 2.2 Remaining mathematics and review

[implication | unchecked | class] The ERH consumer changes no anchor count in this report. The coordinator must decide whether the pin, archive interpretation, compiler flags, independent replay and imported dependencies meet the project acceptance rule. The archive alone cannot identify a historical Mathlib revision. The result is for the verified baseline above.

[conjecture | unchecked | universal] For rational ABC the remaining uniform optimum inequality is in §1.5. For the field and relative statements the missing step is an explicit field-uniform inequality with the archive discriminant coefficients and tower constants. Vojta needs the height and counting dictionary plus the explicit exceptional-set, modulus and unbounded-degree estimates. Zilber–Pink needs the period-data realization, archive comparisons for special loci and effective bounds, plus the missing model and geometric clauses. Schanuel has no direct archive endpoint here. No negative type test rules out a future implication.

## 3. HUNCHES & UNEXPLORED BRIDGES

none

## 4. FAILED / REFUTED / NEGATIVE REGISTER

No new mathematical refutation. The interruption in §2 supplies no evidence against either theorem. The following diagnostic failures are kept separate from successful results.

* The first dependency pass quarantined any non-root name ending in `.statement`. The copied and direct checks stopped on the proved `Reflection.Mirror.Twist.statement` in `Reflection/Mirror/TwistMain.lean:18–25`. Inspection and its own axiom command established its origin. The Vojta pass then flagged the private induction lemma at `Mathlib/RingTheory/Spectrum/Prime/ChevalleyComplexity.lean:430`. The revised checks recognize those two exact internal names and continue to traverse their bodies. The archive's placeholder names remain blocked. No axiom exception was added.
* An initial attempt to load attribute extensions in a standalone driver failed before loading. A separate elaborated inventory now tests the registered attributes against a known positive control. The proof walk retains extension initialization off. A help invocation of leanchecker selected the default project and was stopped. Only the explicitly named successful replays are counted.
* The first auxiliary ABC consumer selected the positivity field instead of the `IsLeast` field. It exited 1 and its failed elaboration printed `sorryAx`. The corrected consumer uses the actual leastness proof and passes both compilation and replay. The archive and external sources were unchanged.
* A first patch counter treated a binary numstat field as an integer. The completed scan separately counts binary entries and examines the applied text. Only that completed inventory is used.

## 5. DO-NOT-REDO & KILL CRITERIA

* If a job was interrupted or only queued, require a fresh completion receipt before reporting any axiom or type result for it.
* If an ERH candidate only proves the open strip, require the boundary step before accepting the archive statement.
* If a proof uses an archive placeholder, an unapproved axiom, an unsafe or partial logical dependency, or an unreviewed compiler override, quarantine the claim. Separate ambient registrations from proof dependencies.
* If the source or dependency pin changes, recompute the source graph, object hashes and kernel receipts. If a receipt is missing or a comparison throws an exception, leave that result unresolved.
* If an ABC argument uses only the published cutoff, stop the direct multiplier substitution. Test the optimum instead. If a port uses input clauses, retain those clauses in its conclusion.

The two Markdown seals below use SHA-256 with just the report and inbox digest slots of their own completion records set to 64 zeros. The verifier seal hashes its exact bytes. The raw file digests are supplied at handoff.

```yaml
completion_record:
  proved: "[theorem | kernel_verified | universal] Direct ERH for every number field in Type, with all positive-real-part zeros covered. Rational ABC is equivalent to the archive bound on the optimal multiplier for every n."
  open_assumptions: "Coordinator review of the direct ERH receipt. External builds 5/7. Zilber–Pink interrupted and Schanuel unobserved. The ABC optimum bound, field versions and quantitative bridges remain open."
  hunches: "none"
  refuted: "none"
  do_not_redo: "If only the open strip or the external ABC cutoff is supplied, stop that substitution. Reject any archive stub dependency."
  gate_c_delta: "0/6"
  research_leverage: "VERY_HIGH — the literal ERH target has a direct imported proof at the tested pin."
  audit_needed: "Check the boundary, Mathlib binding, ambient implementation flags and fresh kernel replay before promotion."
  next_attack: "On newly authorized capacity, rebuild the two missing targets and run their preserved comparison drivers before counting them."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_openai_lean4341_kernel_verify_0a7d702.md 10e5e49a4cac4c5998e464714eeaa8a092817257489be6daddb1cc6e9d37b4cd"
    verifier: "attacks/checks/astra63_w20_openai_lean4341_kernel_verify_check.py 588f64b26d2891669b6cb775ae7972b575184091147412676b6f77a4f985a39e"
    inbox: "wiki/inbox/20261213-053629_astra63-w20_openai-lean4341-kernel-verify_7006.md 370826089cb00ba3f2fced30673060e74ffd713084f4ac7a81b40d4fb49cba3c"
```
