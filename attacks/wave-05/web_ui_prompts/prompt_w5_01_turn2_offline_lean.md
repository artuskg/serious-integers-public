# W5-01 Turn-2 Continuation — Offline-Sandbox Authorization (`DirectArrow_Artin_Dedekind.lean`)

**OFFLINE SANDBOX MODE AUTHORIZED:** Thank you for respecting the no-download rule and honestly reporting `lean: command not found`. Our host environment runs **pinned Lean `4.34.1` (`5045d005`) + full Mathlib `v4.34.1` (`d13f23b7`)** with precompiled unmodified `statements_only` `.oleans` locally in ~15 seconds and will return exact compiler diagnostics in Turn 3 if any minor Mathlib API repair is needed!

### Strict Turn-2 Rules
1. **Do NOT attempt to run `lean`, `lake`, `elan`, or `curl`**, and **NEVER** invoke any GitHub connector or external repository action. Do NOT decline for lack of a local Lean binary.
2. **Direct Archive Imports ONLY:** `import ArtinHolomorphy` and `import DedekindConjecture`. Never edit archived modules, never re-declare copies of `Statement`, never reference `*.statement`.
3. **Zero `sorry`, zero `admit`, zero custom `axiom`**, end with `#print axioms` on all 3 locked theorems.
4. **MANDATORY INLINE VERBATIM CODE BLOCK (DOWNLOAD-PROOF):** Print the **ENTIRE, COMPLETE, VERBATIM** `DirectArrow_Artin_Dedekind.lean` file inside a **single fenced ```` ```lean ```` code block** directly in your main reply (in addition to optionally saving `/mnt/data/DirectArrow_Artin_Dedekind.lean`). Never use `.zip` bundles.

### Verified Mathlib `v4.34.1` `#check` Types (Confirmed Locally)
```lean
NumberField.dedekindZeta : (K : Type u_1) → [Field K] → [NumberField K] → ℂ → ℂ
@HasProd.mul : ∀ {α β : Type*} [CommMonoid α] [TopologicalSpace α] {f g : β → α}
  {a b : α} {L : SummationFilter β} [ContinuousMul α],
  HasProd f a L → HasProd g b L → HasProd (fun b => f b * g b) (a * b) L
@Differentiable.mul : Differentiable 𝕜 a → Differentiable 𝕜 b → Differentiable 𝕜 (a * b)
IntermediateField.normalClosure : (F K L : Type*) → [Field F] → [Field K] → [Field L] → [Algebra F K] → [Algebra F L] → IntermediateField F L
```
*(Remember from `ArtinHolomorphy.lean`: `Q.inertia (L ≃ₐ[K] L)` is `Ideal.inertia`, `ArtinHolomorphy.ArtinL.IsFrobeniusAt`, `ArtinHolomorphy.ArtinL.IsEulerFactor`, and `NumberField.dedekindZeta` has its Euler product over `HeightOneSpectrum (𝓞 K)` on `1 < s.re`.)*

### Locked Target Signatures (Prove ALL THREE Verbatim)
1. `theorem artinHolomorphy_implies_dedekindQuotient : ArtinHolomorphy.Statement → DedekindConjecture.Quotient`
2. `theorem artinHolomorphy_implies_dedekindCompositum : ArtinHolomorphy.Statement → DedekindConjecture.Compositum`
3. `theorem artinHolomorphy_implies_dedekindConjecture : ArtinHolomorphy.Statement → DedekindConjecture.Statement`

Write the complete, self-contained, zero-`sorry` Lean `4.34.1` proof now (decomposing cleanly into: normal closure in `Type 0`, Maschke/semisimple decomposition of the permutation module $\mathbb{C}[G/H]$ and compositum virtual module $\mathbb{C}[G/(H\cap J)] \oplus \mathbb{C}[G/\langle H,J\rangle] \cong \mathbb{C}[G/H] \oplus \mathbb{C}[G/J] \oplus W$ via Grassmann `dim V^{H∩J} - dim(V^H + V^J) ≥ 0`, local inertia-invariant Frobenius determinant matching $\prod_{w\mid v} (1 - (Nw)^{-s})$ at ALL primes including ramified primes, and finite `HasProd` / `Differentiable.mul` assembly on `1 < s.re`). Print the **entire** `.lean` file verbatim inside ONE ```` ```lean ```` fence in your reply!
