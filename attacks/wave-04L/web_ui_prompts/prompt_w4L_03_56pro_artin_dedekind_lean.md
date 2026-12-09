# W4L-03 — Direct Lean 4.34.1 Proof Importing `statements_only`: `ArtinHolomorphy.Statement ⇒ DedekindConjecture.Statement`

You have the attached `statements_only.tar` containing 41 unmodified Lean 4 statement files (`statements_only/statements_only/*.lean`).

## Mission (Strict Zero-Spec-Drift Lean 4.34.1 Formalization)

Build a Lean 4.34.1 + full Mathlib Lake project that places the **exact, byte-for-byte unmodified** archived files:
- `ArtinHolomorphy.lean`
- `DedekindConjecture.lean`

directly as importable modules (do NOT edit a single character of those files), and write a single file **`DirectArrow_Artin_Dedekind.lean`** that directly imports them:

```lean
import ArtinHolomorphy
import DedekindConjecture
```

and proves the exact verbatim full-file theorem directly against the imported `statements_only` definitions:

```lean
theorem artinHolomorphy_implies_dedekindConjecture :
    ArtinHolomorphy.Statement → DedekindConjecture.Statement
```

### Mathematical Proof Blueprint (Already Verified — Formalize Directly Against the Imported Files!)
1. **`DedekindConjecture.Quotient` (arbitrary finite extension $E/k$ of number fields, NOT necessarily Galois):**
   - Pass to a finite Galois closure $L/k$ with $G = \operatorname{Gal}(L/k)$, $H = \operatorname{Gal}(L/E)$.
   - Decompose the permutation module $\mathbb{C}[G/H] \simeq \mathbf{1} \oplus W_H$ by Maschke's theorem, where $W_H$ has no trivial constituent (hence splits into nontrivial irreducible representations $\rho \in \operatorname{Irr}(G) \setminus \{\mathbf{1}\}$).
   - Connect the Euler product in `ArtinHolomorphy.ArtinLSeries.ArtinConjecture` (including `inertiaInvariants` at ramified primes) to `DedekindConjecture.dedekindZeta` on $\Re s > 1$: $L(s, \mathbb{C}[G/H]) = \zeta_E(s)$ and $L(s, \mathbf{1}) = \zeta_k(s)$.
   - Apply `ArtinHolomorphy.Statement` to each nontrivial irreducible constituent of $W_H$ and multiply the resulting entire functions to produce the `Differentiable ℂ g` required by `DedekindConjecture.Quotient`.
2. **`DedekindConjecture.Compositum` (arbitrary `K M : IntermediateField ℚ (AlgebraicClosure ℚ)`, WITHOUT assuming $K \cap M = \mathbb{Q}$ or linear disjointness):**
   - Pass to a common finite Galois closure $L/\mathbb{Q}$ of $K \sqcup M$ with $G = \operatorname{Gal}(L/\mathbb{Q})$, $H = \operatorname{Gal}(L/K)$, $J = \operatorname{Gal}(L/M)$, $I = H \cap J = \operatorname{Gal}(L/(K \sqcup M))$, $U = \langle H, J \rangle = \operatorname{Gal}(L/(K \sqcap M))$.
   - Inside $\operatorname{Fun}(G, \mathbb{C})$, the subspaces $\tilde{V}_H, \tilde{V}_J \subseteq \tilde{V}_I$ satisfy $\tilde{V}_H \cap \tilde{V}_J = \tilde{V}_U$ and $\tilde{V}_H + \tilde{V}_J \subseteq \tilde{V}_I$, so $W = \tilde{V}_I / (\tilde{V}_H + \tilde{V}_J)$ is an **effective** finite-dimensional $\mathbb{C}[G]$-module with $V_I \oplus V_U \simeq V_H \oplus V_J \oplus W$ and $\dim W^G = 1 + 1 - 1 - 1 = 0$!
   - By Artin formalism + `ArtinHolomorphy.Statement`, $g(s) = L(s, W)$ is entire and satisfies $g(s) \cdot (\zeta_K(s)\zeta_M(s)) = \zeta_{K \sqcup M}(s)\zeta_{K \sqcap M}(s)$ for all $\Re s > 1$.

## Strict Formal Verification Rules
1. **NO tautological product-presentation wrappers!** (A prior Lean blueprint merely assumed a product-presentation premise tautologically equivalent to `DedekindConjecture` — DO NOT do that!) You MUST prove the theorem from `ArtinHolomorphy.Statement` itself!
2. **NO `sorry`, NO `admit`, NO custom `axiom`, and NEVER reference `ArtinHolomorphy.statement` or `DedekindConjecture.statement`.**
3. Compile `DirectArrow_Artin_Dedekind.lean` in your sandbox with Lean 4.34.1 + full Mathlib and run `#print axioms` on every theorem.
4. **Honest Partial-Progress Rule (if Mathlib 4.34.1 lacks a local-to-global Artin-Euler-factor bridge):** Do NOT fake a proof or insert `sorry`! Prove EVERY finite-group representation-theoretic theorem (`V_I ⊕ V_U ≃ V_H ⊕ V_J ⊕ W`, `W^G = 0`, Maschke decomposition into `ArtinHolomorphy`'s exact representation types, product of entire `HasProd` witnesses) completely with zero `sorry`, and ONLY if the Mathlib ramified-prime Artin-induction-to-`dedekindZeta` identity exceeds the run budget, isolate THAT exact local Euler-factor identity as an explicitly named, non-tautological hypothesis `ArtinInductEulerEq` and prove `artinHolomorphy_implies_dedekindConjecture_of_inductEuler` cleanly (documenting clearly what was proved unconditionally vs. what bridge remains).

## Individual Deliverables ONLY (CRITICAL: NO `.zip` BUNDLES!)
Do NOT package outputs into any `.zip` or `.tar` archive (`.zip` downloads are blocked by browser policy). Produce **only individual downloadable files**:
1. `DirectArrow_Artin_Dedekind.lean` — complete Lean 4.34.1 source importing the exact unmodified archive files.
2. `DirectArrow_Artin_Dedekind.setup.json` — toolchain, Mathlib commit/version, compile exit code, and `#print axioms` output.
3. `W4L_03_DirectLean_Report.md` — concise summary of exact compiled theorems, axiom audit, honest boundary of what compiled unconditionally vs. any isolated Mathlib bridge, and exact compiler output.
