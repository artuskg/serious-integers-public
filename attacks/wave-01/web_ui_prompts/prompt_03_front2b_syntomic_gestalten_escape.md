# Stage-B Self-Contained Prompt 03 (Front 2B): Syntomic/Prismatic & Relative-Addition (Gestalten) Escapes — Pure Mathematical Audit

**Premise:** Assume Levent Alpöge's 41 Lean 4 statements in the attached `statements_only.tar` are mathematically sound. We are in **Stage B (active building and proving)**. Do **NOT** dismiss syntomic, prismatic, $p$-adic Hodge, or 6-functor *Gestalten* frameworks because of formalization effort or Mathlib coverage—judge them **purely by mathematical correctness and proved obstructions**.

## Exact Mathematical Context
Two high-powered arithmetic-geometry tracks have reached very sharp concrete frontiers:
1. **Syntomic / Prismatic Exterior Determinant Track:** Produces exterior lines $J_k$ with $\frac{1}{w}\log\operatorname{covol}(J_k) = \log R_* - h + o(h)$ and exponentially short vectors on the large-deficit locus $\mathcal{D}_\varepsilon$. However:
   - Any *fixed* rational scalar detector $L = \mathcal{O}(\{0\}) \to \mathcal{O}_X^N$ incurs linear finite-place pole loss $\ge m h - O(1)$ on balanced triples (`c_raw = 7p^n + 1`).
   - An independent lower volume bound on the same lattice $J_k$ is missing.
2. **Relative Addition Geometry / Scholze *Gestalten* Track:** Varies compatible addition on a fixed metrized multiplicative monoid. However:
   - Local transport $f_s(x) = x\exp(s\log_p x)$ is a strict coboundary of $x\log x$ and has unbounded dyadic discrepancy $2v_2(1+w)$ on $(2, 2^m-1, 2^m+1)$.
   - Pairwise relative modifications produce a **nonzero rational $H^1$ triple curvature class** $c_{12} + c_{23} + c_{31} \neq 0$ with three separately detected pair-supported mixed components.

## Your Goal (Prove a Concrete Escape or Sharp No-Go!)
1. **Syntomic/Prismatic escape:** Can a *non-fixed* (twist-indexed or crystalline/prismatic Frobenius-eigenline) detector—or a Nov-2026-GRH-style multi-twist Gram ratio $Z(1)/Z(\xi_\iota)$—supply an independent lower volume bound on $J_k$ without triggering the linear pole loss on balanced triples $7p^n + 1$? Write down the exact candidate map and test it explicitly on $a + b = c$ with $c = 7p^n + 1$!
2. **Triple-curvature escape:** Construct an explicit coefficient modification or terminal determinant map $\tau$ that annihilates the rational $H^1$ triple curvature $c_{12} + c_{23} + c_{31}$ **while provably retaining the regulator / height deficit** (unlike naive $\det V \simeq \det A \otimes \det B$, which kills extension classes and regulators simultaneously!). Or prove that no linear/determinantal projection on the same finite-rank extension can kill $c_{12}+c_{23}+c_{31}$ while keeping the regulator visible.
