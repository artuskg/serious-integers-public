# W5-04 Turn-2 Continuation — Turn-1 Transport Compiled (`38/38`, `0` Warnings!) + Offline-Sandbox Authorization to Finish `E08-Joint`

**GREAT NEWS + OFFLINE SANDBOX MODE AUTHORIZED:**
1. Your Turn-1 partial file `DirectArrow_BombieriLang_Hyperedge.lean` ALREADY **compiled unchanged on our local pinned Lean `4.34.1` + Mathlib `d13f23b7` with `exit 0`, `0` errors, `0` warnings, `38/38` theorems, `0` nonstandard axioms!**
2. **Brilliant mathematical catches in your Turn-1 report (`§3–§5`)** — BOTH of your repairs are endorsed:
   - **Repair 1 (`Site (V.M + 1)`):** Append the primitive element `θ` as coordinate `V.M + 1` (with normalized ratios permuted so coordinate `0` is `1`) so `IntermediateField.adjoin ℚ (Set.range x) = ⊤` holds over `ℚ` and `g + 1` matches `ack 19 ((g + 1) + 5) = ack 19 (g + 6)` on the nose!
   - **Repair 2 (Univariate integer polynomial product):** Use `0 < n` to pick one transcendental coordinate `t_j = coord(T j) / coord(b)`, multiply all nonzero primitive integer univariate polynomials of degree `≤ d` and `ℓ₁`-norm `≤ 2^(2d(L+1))`, and homogenize in `X (T j)` and `X b` (handling `[1 : √2]` and all algebraic points of degree `≤ d`, plus the vacuous `d = 0` / `D = 0` cases!).

### Strict Turn-2 Rules
1. **Do NOT attempt to run `lean`, `lake`, `elan`, or `curl`**, and **NEVER** invoke any GitHub connector or external repository action. Do NOT decline for lack of a local Lean binary — our host compiles your complete `.lean` file locally in ~25s and returns exact diagnostics in Turn 3 if any minor API polish is needed!
2. **Direct Archive Imports ONLY:** `import BombieriLangHeights`, `import BombieriLangConjecture`, `import BombieriLangHypersurface`. Never edit archived modules, never re-declare copies of `Statement`, never reference `*.statement`.
3. **Zero `sorry`, zero `admit`, zero custom `axiom`**, end with `#print axioms` on ALL FIVE locked theorems.
4. **MANDATORY INLINE VERBATIM CODE BLOCK (DOWNLOAD-PROOF):** Print the **ENTIRE, COMPLETE, VERBATIM** updated `DirectArrow_BombieriLang_Hyperedge.lean` file (keeping your already-compiling 38 transport lemmas and adding the full proofs of all 5 locked theorems!) inside a **single fenced ```` ```lean ```` code block** directly in your main reply (in addition to optionally saving `/mnt/data/DirectArrow_BombieriLang_Hyperedge.lean`). Never use `.zip` bundles.

### Locked Target Signatures (Prove ALL FIVE Verbatim)
1. `bombieriLangConjecture_implies_withForms`
2. `bombieriLangHeights_implies_generalOver`
3. `generalOver_implies_oneHypersurfaceOver`
4. `sizedDataExist_unconditional`
5. `theorem bombieriLang_joint_implies_hypersurface : BombieriLangHeights.Statement → BombieriLangConjecture.Statement → BombieriLangHypersurface.Statement`

*(Tip for `Field.exists_primitive_element`: confirmed in Mathlib `v4.34.1`! For `Site.basis` / `Site.D` / `Site.dual`, build the derivations cleanly via `Derivation` / `KaehlerDifferential.D` and the transcendence basis `t` extracted from the generators!)*

Write the complete, zero-`sorry` Lean `4.34.1` proof now and print the **entire** `.lean` file verbatim inside ONE ```` ```lean ```` fence in your reply!
