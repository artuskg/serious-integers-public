# Wave 6 Formalization Batch `W6-L3` (`6 Pro`) — Complete Lean `4.34.1` Formalization of General Dedekind-Domain GRH-Free Reciprocity, Genuine $A_5$ Quintic $h(T) = T^5 + 20T + 16$ & Rational $\mathbb{Q}(\rho)$ Obstruction

## Objective (Zero Proxy Structs — Concrete Mathlib Number Theory!)
Upgrade our verified Wave 5 `W5-07` and `W5-05` algebraic number theory breakthroughs into a **100% self-contained, kernel-verified Lean `4.34.1` (`Mathlib v4.34.1`) module** covering THREE concrete, reusable Mathlib theorems (ZERO abstract proxy structs!):

### Part I — General Number-Field / Dedekind-Domain GRH-Free Principal-Ideal Reciprocity Theorem!
Prove directly in Mathlib `v4.34.1` (for ANY number field `K : Type*`, `[Field K]`, `[NumberField K]`, with ring of integers `𝓞 K` and `ClassGroup (𝓞 K)`):
```lean
theorem grh_free_principal_ideal_reciprocity
    {K : Type*} [Field K] [NumberField K]
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (α : K) (hα : α ≠ 0)
    (hqα : IsIntegral ℤ ((q : K) * α))
    (hpα : IsIntegral ℤ ((p : K) * α⁻¹))
    (hnorm : |(Algebra.norm ℚ α : ℚ)| = (p : ℚ) / (q : ℚ)) :
    ∃ (P Q : Ideal (𝓞 K)),
      P.IsPrime ∧ Q.IsPrime ∧
      Ideal.absNorm P = p ∧ Ideal.absNorm Q = q ∧
      ClassGroup.mk0 ⟨P, P.ne_bot_of_absNorm_prime ...⟩ =
      ClassGroup.mk0 ⟨Q, Q.ne_bot_of_absNorm_prime ...⟩
```
*(Clean proof blueprint in Mathlib `v4.34.1`: let $a = \langle q\alpha, hq\alpha\rangle \in \mathcal{O}_K$ and $b = \langle p\alpha^{-1}, hp\alpha\rangle \in \mathcal{O}_K$; note $a \cdot b = (p q : \mathcal{O}_K)$, and write the fractional ideal $(\alpha) = \mathfrak{A} \mathfrak{B}^{-1}$ in lowest terms via `NormalizedFactors` / `UniqueFactorizationMonoid` on `Ideal (𝓞 K)`! Since $q \cdot \mathfrak{A} \mathfrak{B}^{-1} = (a) \subseteq \mathcal{O}_K$ and $\gcd(\mathfrak{A}, \mathfrak{B}) = 1$, $\mathfrak{B} \mid (q)$; similarly $\mathfrak{A} \mid (p)$. Taking `Ideal.absNorm`, $\mathrm{absNorm}(\mathfrak{A}) \mid p^n$, $\mathrm{absNorm}(\mathfrak{B}) \mid q^n$, and $\mathrm{absNorm}(\mathfrak{A}) / \mathrm{absNorm}(\mathfrak{B}) = |N_{K/\mathbb{Q}}(\alpha)| = p/q$ with $\gcd(p, q) = 1$, which forces $\mathrm{absNorm}(\mathfrak{A}) = p$ and $\mathrm{absNorm}(\mathfrak{B}) = q$! Any ideal of prime `absNorm` is prime (in fact maximal!), and $(\alpha) = \mathfrak{A} \mathfrak{B}^{-1}$ directly gives `ClassGroup.mk0 A = ClassGroup.mk0 B`!!)*
- Also include **all three verified concrete GRH-free reciprocity certificates** `(29, 23)`, `(227, 211)`, `(29, 227)` for $f(T) = T^5 - T^3 + T^2 + T - 1$ (explicit polynomial norm equations verified algebraically!) plus a **negative control** showing why `p ≠ q` or integrality is necessary!

### Part II — Exact Arithmetic of the Quintics ($S_5$ Refutation + Genuine $A_5$ Replacement $h(T) = T^5 + 20T + 16$)
Prove directly over `ℤ[X]` and `(ZMod p)[X]` (NO `native_decide`, pure `ring` / `decide` / `linear_combination`!):
1. **$f(T) = T^5 - T^3 + T^2 + T - 1$ ($\mathrm{disc} = 1609$, $S_5$):**
   - Prove irreducibility of $f \pmod 2$ (no root in $\mathbb{F}_2$ and no irreducible quadratic factor $T^2+T+1$ dividing $f$ mod $2$!) and exact $(2,3)$ factorization $f \equiv (T^2 + 2T + 2)(T^3 - 2T^2 + T + 3) \pmod 7$ with both factors irreducible mod $7$ (confirming a 2-cycle + 3-cycle Frobenius element, hence a transposition $\implies \mathrm{Gal}(f) \cong S_5$!).
   - Prove the exact resultant/discriminant identity $\operatorname{Res}(f, f') = 1609$ (via explicit Bézout identity $U f + V f' = 1609$ in $\mathbb{Z}[X]$ computed in SymPy!) and primality of `1609`!
2. **$g(T) = T^5 - 2T^4 + 2T^3 - T^2 + 1$ ($\mathrm{disc} = 2209 = 47^2$, $D_5$):**
   - Prove the exact Bézout identity $U_g g + V_g g' = 2209$ (or explicit polynomial discriminant $= 47^2$) and explicit modular factorizations refuting $A_5$!
3. **Genuine $A_5$ Replacement $h(T) = T^5 + 20T + 16$ ($\mathrm{disc} = 32000^2$):**
   - Prove the exact polynomial discriminant identity $\operatorname{disc}(h) = 32000^2 = 1024000000$ via explicit Sylvester determinant / resultant identity in $\mathbb{Z}[X]$,
   - Prove exact Frobenius factorizations of $h(T) \pmod p$ for representative primes of EVERY non-identity $A_5$ class (`2A`, `3A`, `5A`, `5B` — e.g. at least 2 primes per class, verified in SymPy including the Vandermonde orientation $\prod_{i<j}(\alpha^{p^j}-\alpha^{p^i}) \equiv \pm 32000 \pmod p$ for `5A` vs `5B`!),
   - Directly import unmodified `ArtinHolomorphy` and `ExtendedRiemannHypothesis` from `statements_only.tar` and link the 5-class Euler identity $E_J = E_R E_{\chi_{3a}}$ cleanly to the genuine 4-constituent `HasProd` archive bridge!

### Part III — Full Rational-Coefficient $\mathbb{Q}(\rho)$ Pure-Cubic Obstruction (Closing `W5-05`'s Integer-Only Limitation!)
In `W5-05`, the Lean proof only handled integer coordinates `(a, b, c) ∈ ℤ³`. Upgrade it cleanly to **ALL rationals** `(a, b, c) ∈ ℚ³`:
- Let $K_\rho = \mathbb{Q}[T]/(T^3 - T - 1)$ (concretely `AdjoinRoot (X^3 - X - 1 : ℚ[X])` or explicit 3-tuple multiplication on `ℚ × ℚ × ℚ`!).
- Prove directly in Lean `4.34.1` that for **ALL** `a b c r : ℚ`, if `(a + b ρ + c ρ²)^3 = r`, then `b = 0 ∧ c = 0` (clearing denominators cleanly into the integer `(6b + 9c)^2 = 69 c^2` descent — ZERO gap between integers and rationals!) plus positive + negative controls!

## Strict Execution & Offline Sandbox Rules (Mandatory)
1. **Offline Sandbox Mode:** Python/SymPy available in your sandbox; **NO `lean`/`lake` binary**, **NO internet access**, **NO `.zip` archives**. Use `set_option autoImplicit false`, bounded `set_option maxHeartbeats 1600000` (NEVER `0`), ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`.
2. **Mandatory Delivery Format:** Print the **ENTIRE** Lean file `Wave6_Reciprocity_A5Quintic_And_PlasticQ_Formal.lean` verbatim inside **ONE single ```` ```lean ```` fenced code block** in your response, followed by a short list of any uncertain Mathlib `v4.34.1` API names for our local compiler loop.
