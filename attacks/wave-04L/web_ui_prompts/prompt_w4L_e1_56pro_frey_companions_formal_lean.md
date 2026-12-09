# Stage-B Wave 4L-e1 (`GPT-5.6-Pro`) — Formalizing Brief #1 Frey Companions, Signed Separators & Ribet Oldform (`B73–B75`) in Lean 4.34.1

### CRITICAL EXECUTION & DELIVERY RULES (READ FIRST)
1. **Offline Sandbox Mode (`GPT-5.6-Pro`):** Do **NOT** run `lake`, `elan`, or `curl`. This sandbox has no Lean binary or outbound network.
2. **NO External Connectors:** NEVER invoke any GitHub connector, external repository, PR, or branch action.
3. **MANDATORY INLINE VERBATIM CODE BLOCK (DOWNLOAD-PROOF):** You **MUST** print the **entire, complete, verbatim** Lean `4.34.1` file inside a **single fenced ```` ```lean ```` code block** directly in your main reply (in addition to optionally saving `/mnt/data/Wave4_Frey_Companion_And_Separators_Formal.lean`). Never use `.zip` bundles.
4. **Zero `sorry`, zero `admit`, zero custom `axiom`**, end with `#print axioms` for EVERY public theorem, and include **Layer-2 non-vacuity (`exists_nontrivial_satisfier`) & falsifiability (`exists_counterexample_without_key_hyp`)** companions for every custom conditional theorem!
5. **Lean 4.34.1 Tips:** Use `import Mathlib`, `set_option autoImplicit false`, `QuotientAddGroup.quotientKerEquivOfSurjective`, explicit `(2 : ℝ)` casts in `smul`, and avoid `λ` as a variable name.

---

### Mathematical Targets to Formalize (`Wave4_Frey_Companion_And_Separators_Formal.lean`, `namespace Wave4Frey`)

Formalize ALL THREE verified Front 2 Brief #1 building blocks (`B73`, `B74`, `B75`):

#### Part A — Five-Level Symplectic Duality, Saturation & Exact Old/New Smith Splits (`B73`)
1. Define the standard $2\times 2$ symplectic matrix $J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ over $\mathbb{Z}$ and prove $J_2^2 = -I_2$, $J_2^T = -J_2$, $\det J_2 = 1$.
2. Define a `SymplecticPairingData` structure (or prove directly for integer $2\times 2$ matrices $U, V$ with $U V = m I_2$, $\det U = d_1 d_2$, $\det V = e_1 e_2$) capturing:
   - Exact five-level pairings `(4, 128, 1536, 8192, 368640)` and their 2-adic / odd factorizations:
     `4 = 2^2 * 1`, `128 = 2^7 * 1`, `1536 = 2^9 * 3`, `8192 = 2^13 * 1`, `368640 = 2^13 * 45`, plus `45 = 9 * 5` and `k=9` odd part `1239 = 21 * 59 = 3 * 7 * 59`.
   - Exact matrix factorization theorem: if $U = 5 U_2$, $V = 9 V_2$ with $U V = 368640 I_2$ ($U_2, V_2 \in M_2(\mathbb{Z})$), then $U_2 V_2 = 8192 I_2$, and prove the exact Smith invariant product identity:
     `160 * 640 = 2^10 * 100 = 102400`, `576 * 2304 = 1327104`, `160 * 640 * 576 * 2304 = 368640^2`, `160 ∣ 640`, `576 ∣ 2304`, `640 * 576 = 368640`, `160 * 2304 = 368640`.
   - Exact mod-5 rank-zero kernel forcing theorem: if $Q \in M_2(\mathbb{Z})$ satisfies $Q F = 368640 I_2$ (for $F \in M_2(\mathbb{Z})$) and every entry of $Q$ is divisible by $5$ on a sublattice $K \subseteq \mathbb{Z}^2$ (`5 ∣ Q v`), then $5^2 \mid \det(Q|_K)$ (explaining both old factors of $5$!).
   - Exact **Eisenstein trace ideal $8\mathbb{Z}$ theorem**: for any integer $a_p$ and odd prime $p$ with $p + 1 - a_p \equiv 0 \pmod{8}$, prove $8 \mid (p + 1 - a_p)$ and for the Frey congruence $a_p \equiv p + 1 \pmod{8}$ prove exact compatibility under $\mathbb{Z}/8\mathbb{Z}$ arithmetic.
   - Companion Layer-2 theorems: `b73_exists_nontrivial_satisfier` (explicit $2\times 2$ integer matrices $U, V$ with $U V = 368640 I_2$ and $5 \mid U$, $9 \mid V$) and `b73_exists_counterexample_without_divisibility` (showing without $5 \mid Q$, $5^2 \nmid \det Q$ even when $5 \mid \det Q$).

#### Part B — Exact `32766j1` Companion Curve Invariants & Signed Separators `3, 96, 288` (`B74`)
1. Prove the exact factorization of the `32766j1` companion modular degree **`37440 = 2^6 * 3^2 * 5 * 13 = 64 * 9 * 5 * 13`**, and the exact relation between the conductor `32766 = 2 * 3 * 43 * 127` (verify `2, 3, 43, 127` are all prime by `decide` or `norm_num`, and `32766 = 2 * 3 * 43 * 127`!) and the level-16383 sublevel `16383 = 3 * 43 * 127 = 2^14 - 1`.
2. Formalize the exact **signed separator divisibility & index identities** at level `32766` (`3`, `96 = 2^5 * 3`, `288 = 2^5 * 3^2`):
   - `3 ∣ 96`, `96 ∣ 288`, `288 = 3 * 96`, `368640 / 288 = 1280 = 2^8 * 5`, `368640 = 288 * 1280`.
   - General signed separator theorem: for any additive homomorphism $\phi : M \to \mathbb{Z}$ on a lattice $M$ and sublattices $K_1 \subseteq K_2 \subseteq M$ with $\phi(K_1) = d_1\mathbb{Z}$ and $\phi(K_2) = d_2\mathbb{Z}$ ($d_1, d_2 > 0$), prove $d_2 \mid d_1$ and the quotient index $[K_2 : K_1]$ is divisible by $d_1 / d_2$ (when $\phi$ is surjective onto $d_2\mathbb{Z}$)!
   - Companion Layer-2 theorems: `b74_exists_nontrivial_satisfier` and `b74_exists_counterexample_without_containment`.

#### Part C — Level-`16383` Ribet Oldform $\mathbb{Z}[\phi]$ Congruence Arithmetic (`B75`)
1. Define the golden ring `ZPhi := ℤ × ℤ` (representing $a + b\phi$ with $\phi^2 = \phi + 1$) with exact multiplication `zphiMul (a, b) (c, d) = (a*c + b*d, a*d + b*c + b*d)`, conjugation `zphiConj (a, b) = (a + b, -b)`, trace `zphiTrace (a, b) = 2*a + b`, and norm `zphiNorm (a, b) = a^2 + a*b - b^2`.
2. Prove:
   - `zphiNorm_mul`: `zphiNorm (zphiMul x y) = zphiNorm x * zphiNorm y` (multiplicativity of the norm!).
   - `zphi_mul_conj`: `zphiMul x (zphiConj x) = (zphiNorm x, 0)`.
   - **Exact ramified-5 ideal theorem in $\mathbb{Z}[\phi]$:** Let $\sqrt{5} = (-1, 2) \in \mathbb{Z}[\phi]$ (representing $2\phi - 1$). Prove `zphiMul (-1, 2) (-1, 2) = (5, 0)` and `zphiNorm (-1, 2) = -5`. Prove that $5 \mid \operatorname{zphiNorm}(x) \iff 5 \mid (2 x.1 + x.2)$ (equivalently $x \in (\sqrt{5})$), and that if $x \in (\sqrt{5})$ is a multiple of $\sqrt{5}$ ($x = \operatorname{zphiMul}(-1, 2)\, y$) AND its conjugate is also divisible by $\sqrt{5}$ in the same rational prime, then $5 \mid \operatorname{zphiNorm}(x)$ ALWAYS, while $5^2 \mid \operatorname{zphiNorm}(x) \iff 5 \mid x.1 \land 5 \mid x.2$ (proving the exact `√5` vs `5` valuation dichotomy for Ribet congruences over `ℤ[φ]`!).
   - Companion Layer-2 theorems: `b75_exists_nontrivial_satisfier` (`x = (-1, 2)` has `5 ∣ norm` but `¬(25 ∣ norm)`, while `x = (5, 0)` has `25 ∣ norm`) and `b75_exists_counterexample_without_norm_div5` (`x = (1, 0)` has `norm = 1`).

End with `#print axioms` for EVERY public theorem in `Wave4Frey`. Print the ENTIRE file inside ONE ```` ```lean ```` fenced code block in your reply!
