# A counterexample to Row19.Supply

## 1. LOAD-BEARING PROVED

Paper proof. [Recorded scope](../wave-20/ACTIVE_ERRATA.md?plain=1#L405) · [Conditional trimmed decoder](../lean_direct/Row19_GM_CellDecoder.lean#L188-L195)

1. **Unconditional Disproof of `Row19.Supply` via Shifted Reciprocals (Claim 1 — `VERIFIED`)** `[counterexample | independent_audit | universal]` (`exec: false`)
   - **Exact Statement:** $\neg\,\mathrm{Row19.Supply}$ (as defined in [Row19_Core_Kernel.lean](../lean_direct/Row19_Core_Kernel.lean#L31-L36)). Specifically, for $d = 1$, $n = 1$, $F = \mathbb{Q}$, every $N \ge \mathrm{tower}\;9\;(4\cdot 10^9 + 1)$ (and ignoring the tower cutoff, $N = 1$ and every $N \ge 3$), $a = N^2 + 1$, $A = B = \{a + 1, \dots, a + N\} \subset \mathbb{Q}$, and $C = A^{-1}$, all hypotheses of `Row19.Supply` hold ($\#A = \#B = \#C = N$, $0 \notin A$, $0 \notin C$, $\#(A+B) = 2N - 1 \le N^{3/2}$), while `Row19.Certificate A C N 1` is false ($8 P \sum_{z \in C} r(z) > 6 N^2 > N^{3/2}$ for all $N \ge 1$), and $\#(A \cdot C) = N^2 - N + 1$ for all $N \ge 1$ ($> N^{3/2}$ for all $N \ge 2$).
   - **Targeted Non-Vacuity / Boundary / Excluded Disclosure:** Verified non-vacuity of `Row19.Certificate A C N 1` via explicit satisfier $A = B = (N^2+1)+\{1..N\}$, $C = \{(N^2+N+2)^t : 1 \le t \le N\} \subset \mathbb{Q}$ for all $N \ge 2^{20}$ (including $N \ge \mathrm{tower}\;9\;(4\cdot 10^9+1)$); boundary-tested $N \in \{1,2,3,4,5,10\}$ exposing the unique sum-hypothesis failure at $N = 2$ and strict product tie at $N = 1$.

### Task 1: Line-by-Line Verification of `Row19.Supply` and `Row19.Certificate` (Including All Edge Cases)

Against [Row19_Core_Kernel.lean](../lean_direct/Row19_Core_Kernel.lean#L19-L49), [ErdosSzemeredi.lean](../../statements_only/statements_only/ErdosSzemeredi.lean#L29-L63), [Marks.lean](../lean_direct/row19_core/Marks.lean#L11-L79), and [Decoder.lean](../lean_direct/row19_core/Decoder.lean#L17-L141):

1. **Parameters & All 11 Hypotheses of `Row19.Supply` ([Row19_Core_Kernel.lean](../lean_direct/Row19_Core_Kernel.lean#L31-L36)):**
   Take $d = 1$, $n = 1$, $F = \mathbb{Q}$ (with Mathlib instances `[Field ℚ]` and `[NumberField ℚ]`), any $N \ge \mathrm{tower}\;9\;(10^9 \cdot (1+1)^2 + 1) = \mathrm{tower}\;9\;(4\cdot 10^9 + 1)$, $a = N^2 + 1$, $A = B = \{a + i : 1 \le i \le N\} \subset \mathbb{Q}$ (i.e. `Recip.interval (a : ℚ) N` in [Transport.lean](../lean_direct/row19_core/Transport.lean#L61-L68)), and $C = A^{-1}$:
   - `Module.finrank ℚ ℚ ≤ 1`: holds (`finrank_self ℚ = 1 ≤ 1`; choosing $d = 1$ rather than $d = 0$ avoids vacuity).
   - `A.Nonempty`, `B.Nonempty`, `C.Nonempty`: hold since $N \ge 1$, so $a + 1 \in A = B$ and $(a+1)^{-1} \in C$.
   - `(0 : ℚ) ∉ A`, `(0 : ℚ) ∉ C`: for $1 \le i \le N$, $a + i = N^2 + 1 + i \ge 3 > 0$, and in Lean's `ℚ`, $(a+i)^{-1} = 0 \iff a+i = 0$, so $0 \notin A$ and $0 \notin C$.
   - `#A ≤ N`, `#B ≤ N`, `#C ≤ N`: $i \mapsto (a : \mathbb{Q}) + i$ is injective on `Icc (1 : ℤ) N` (`CharZero ℚ`), and `Inv.inv` is involutive (hence injective) on `ℚ`, so $\#A = \#B = \#C = N \le N$.
   - `tower 9 (10^9 * (n+1)^2 + d) ≤ N`: holds by choice of $N$ at $(d, n) = (1, 1)$.
   - **Real coercion check on `(#(A+B) : ℝ) ≤ (#A * #B : ℝ) * (N : ℝ)^(-(1 / (n+1) : ℝ))`:** In Lean 4, the outer `: ℝ` type annotation in `(-(1 / (n+1) : ℝ))` pushes expected type `ℝ` through `-`, `/`, and `+`, elaborating `(1 / (n+1) : ℝ)` as `(1 : ℝ) / ((n : ℝ) + 1)` (NOT truncated `ℕ` division). This is confirmed directly inside [Row19_Core_Kernel.lean](../lean_direct/Row19_Core_Kernel.lean#L44-L45), where `(marks_decoder ...).1` (typed with `1 / ((n : ℝ) + 1)` in [Marks.lean](../lean_direct/row19_core/Marks.lean#L45)) unifies definitionally with `ThreeSets` ([ErdosSzemeredi.lean](../../statements_only/statements_only/ErdosSzemeredi.lean#L46)), and in [Descent.lean](../lean_direct/row19_core/Descent.lean#L164-L165). Since $A + B = \{2a + s : 2 \le s \le 2N\}$ has cardinality $2N - 1$ and $(2N - 1)^2 \le N^3 \iff (N - 1)(N^2 - 3N + 1) \ge 0$, which holds for $N = 1$ and all $N \ge 3$, the sum hypothesis holds.

2. **Refutation of `Row19.Certificate A C N 1` & Edge-Case Audit ([Row19_Core_Kernel.lean](../lean_direct/Row19_Core_Kernel.lean#L19-L29)):**
   Suppose `(s, M, ν, pop, marks, plus, r)` witnesses `Certificate A C N 1`.
   - **Type of `i` in `compatibleBin`:** Because `ν : ℚ → Fin s → ℤ`, the type parameter `ι` in `compatibleBin A C ν z i` ([Decoder.lean](../lean_direct/row19_core/Decoder.lean#L17-L18)) is the joint valuation vector space $\iota = (\mathrm{Fin}\;s \to \mathbb{Z})$, matching `Fintype.piFinset D` in [Marks.lean](../lean_direct/row19_core/Marks.lean#L51).
   - **`M = 0`, `pop = ∅`, `marks = ∅`, `plus = ∅`, and `0 < s` edge cases:** Since `hs : 0 < s`, `i₀ := ⟨0, hs⟩ : Fin s` exists. If $M = 0$, then `#(pop i₀) ≤ 8*s*16*0^2 = 0` forces `pop i₀ = ∅`, so `{x ∈ A | ¬ ∃ j ∈ pop i₀, j ∈ marks i₀ x} = A`, and `hfew i₀` gives `4 * s * #A < #A`, impossible for $s \ge 1$ and $\#A = N \ge 1$. Likewise `marks i y` cannot be empty on $V$ (each $y \in V$ hits `pop i`), and `plus i x` cannot be empty (forcing $M \ge 1$ and $P := (8s(2(1+1))^2 M^3)^s = (128 s M^3)^s \ge 128$).
   - **Why `marks_decoder` conclusions alone do not contradict $(A, A^{-1})$, yet `Certificate` itself fails:** On $(A, A^{-1})$, `#(A*C) = N^2 - N + 1 > N^{3/2}` AND for every $x \in A$, `hits (A.erase x) C x = N - 1 \le N^{3/2}/4` (so `bad A C (N^{1/2}) = ∅`), meaning **both** conclusions of `marks_decoder` ([Marks.lean](../lean_direct/row19_core/Marks.lean#L45-L46)) are true! Nevertheless, `Certificate A C N 1` fails because `r : F → ℕ` depends only on $z$ while `Candidates A C V ν P` holds for **all** $(x, z) \in A \times C$:
     1. `popular_core` ([Marks.lean](../lean_direct/row19_core/Marks.lean#L11-L14)) yields $V \subseteq A$ with $3N < 4\#V$ and $\forall y \in V,\forall i \in \mathrm{Fin}\;s,\exists j \in \mathrm{pop}\;i,\; j \in \mathrm{marks}\;i\;y$.
     2. The `cand` construction ([Marks.lean](../lean_direct/row19_core/Marks.lean#L48-L66)) yields `Candidates A C V ν P` with $P = (8s(2(1+1))^2 M^3)^s$.
     3. Fix **any** $z \in C = A^{-1}$, and tailor $x := z^{-1} \in A$ to $z$. Then `cand x hx z hz` gives $D \subseteq (\mathrm{Fin}\;s \to \mathbb{Z})$ with $\#D \le P$. For every $y \in V \subseteq A$, $w := y^{-1} \in C$ satisfies $x \cdot z = 1 = y \cdot w$, so $\nu(w) \in D$ and $w \in \mathrm{compatibleBin}\;A\;C\;\nu\;z\;(\nu(w))$ (witnessed by $x \in A, y \in A$). Since $y \mapsto y^{-1}$ is injective on $V$,
        $$\#V \le \#\Big(\bigcup_{\alpha \in D} \mathrm{compatibleBin}\;A\;C\;\nu\;z\;\alpha\Big) \le \sum_{\alpha \in D} r(z) = \#D \cdot r(z) \le P \cdot r(z).$$
     4. Summing over all $z \in C$ ($\#C = N$) and multiplying by $8$ in $\mathbb{N}$:
        $$6N^2 = 2N(3N) < 2N(4\#V) = 8\#C \cdot \#V \le 8 P \sum_{z \in C} r(z).$$
        Casting to $\mathbb{R}$ and applying `price` gives $6N^2 < N \cdot N^{1/2} = N^{3/2}$, which is false for **every** $N \ge 1$. Thus **`¬ Row19.Supply` holds unconditionally**.

---

### Task 2: Exact Verification of Claim 1(c) ($|A \cdot C| = N^2 - N + 1$)

- **Exactness for all $N \ge 1$:** For $a = N^2 + 1$, $A = a + \{1, \dots, N\}$, $C = A^{-1}$, all $N$ diagonal pairs $((a+i), (a+i)^{-1})$ evaluate to $1 \in A \cdot C$ (and $(a+i)/(a+j) = 1 \iff i = j$). If $(a+i)/(a+j) = (a+k)/(a+l)$ with $1 \le i,j,k,l \le N$ and $i \ne j$, cross-multiplication in $\mathbb{Z}$ gives
  $$((i + l) - (k + j))\,a = kj - il.$$
  Since $1 \le kj, il \le N^2$, we have $|kj - il| \le N^2 - 1 < N^2 + 1 = a$. Because an integer multiple of $a$ of absolute value $< a$ must be $0$, we obtain $i + l = k + j$ and $il = kj$, hence $(i - j)(k - i) = 0$; since $i \ne j$, $k = i$ and $l = j$. (This is also kernel-certified in [Common.lean](../lean_direct/row19_core/Common.lean#L29-L78) via `Recip.only_diagonal` and `Recip.diagonal` under `(m : ℤ)^2 < a`.)
  - Consequently, $|A \cdot C| = (N^2 - N) + 1 = N^2 - N + 1$ holds **with zero exceptions for all $N \ge 1$** (only $N = 0$, excluded by `A.Nonempty`, gives $|A \cdot C| = 0 \ne 1$; note also that $a \ge N^2$ already suffices for $|kj - il| \le N^2 - 1 < a$).
- **Comparison with $N^{3/2}$:** Factoring $(N^2 - N + 1)^2 - N^3 = (N - 1)(N^3 - 2N^2 + N - 1) = (N - 1)(N^2(N - 2) + (N - 1))$:
  - At **$N = 1$**, $|A \cdot C| = 1 = 1^{3/2}$ (strict inequality `>` **fails** at $N = 1$).
  - For **all $N \ge 2$** (and in particular all $N \ge \mathrm{tower}\;9\;(4\cdot 10^9 + 1)$), $N^2 - N + 1 > N^{3/2}$ holds strictly, so `ThreeSets`, `ManyTerms`, and `ErdosSzemeredi.Statement` are **not** refuted by this instance.

#### 3A. Small-$N$ Boundary Table ($d = 1, n = 1, a = N^2 + 1, A = B = a + \{1..N\}, C = A^{-1}$, ignoring tower cutoff)

Note that $|V|_{\min} = \lfloor 3N/4 \rfloor + 1$ (minimal integer with $4|V| > 3N$), and $P_{\min} = (8\cdot 1 \cdot 4^2 \cdot 1^3)^1 = 128$ (since $s \ge 1, M \ge 1$, and $r(z) \ge 1$ forces $8P\sum r(z) \ge \max(8N|V|_{\min}, 1024N)$):

| $N$ | $a = N^2+1$ | $\#(A+B) = 2N-1$ | $N^{3/2}$ | Sum hyp $2N-1 \le N^{3/2}$ | $\|V\|_{\min}$ | $8N\|V\|_{\min}$ | $6N^2$ | Contradiction $6N^2 > N^{3/2}$ | $\|A\cdot C\| = N^2-N+1$ | $\|A\cdot C\| > N^{3/2}$ |
|---:|---:|---:|---:|:---:|---:|---:|---:|:---:|---:|:---:|
| **1** | $2$ | $1$ | $1.0000$ | **TRUE** ($1 = 1$) | $1$ | $8$ | $6$ | **HITS** ($6 > 1$) | $1$ | **FALSE** ($1 = 1$) |
| **2** | $5$ | $3$ | $2.8284$ | **FALSE** ($3 > \sqrt{8}$) | $2$ | $32$ | $24$ | **HITS** ($24 > \sqrt{8}$) | $3$ | **TRUE** ($3 > \sqrt{8}$) |
| **3** | $10$ | $5$ | $5.1962$ | **TRUE** ($5 < \sqrt{27}$) | $3$ | $72$ | $54$ | **HITS** ($54 > \sqrt{27}$) | $7$ | **TRUE** ($7 > \sqrt{27}$) |
| **4** | $17$ | $7$ | $8.0000$ | **TRUE** ($7 < 8$) | $4$ | $128$ | $96$ | **HITS** ($96 > 8$) | $13$ | **TRUE** ($13 > 8$) |
| **5** | $26$ | $9$ | $11.1803$ | **TRUE** ($9 < \sqrt{125}$) | $4$ | $160$ | $150$ | **HITS** ($150 > \sqrt{125}$) | $21$ | **TRUE** ($21 > \sqrt{125}$) |
| **10** | $101$ | $19$ | $31.6228$ | **TRUE** ($19 < \sqrt{1000}$) | $8$ | $640$ | $600$ | **HITS** ($600 > \sqrt{1000}$) | $91$ | **TRUE** ($91 > \sqrt{1000}$) |

- **Exact thresholds pinpointed:**
  - `Certificate A C N 1` contradiction ($6N^2 > N^{3/2}$): hits for **all $N \ge 1$** (minimal $N = 1$).
  - Sum hypothesis $2N - 1 \le N^{3/2}$: holds at **$N = 1$** (equality), dips to **false uniquely at $N = 2$**, and holds strictly for **all $N \ge 3$**.
  - Minimal $N$ where `Supply` (ignoring tower cutoff) fails **while** `ThreeSets` ($|A \cdot C| > N^{3/2}$) simultaneously holds: **$N = 3$** (and every $N \ge 3$).

#### 3B. Non-Trivial Admissible Satisfier vs Excluded Instances (Including the `C = A` Trap!)

1. **Concrete Non-Trivial Admissible Satisfier of All `Supply` Hypotheses + `Row19.Certificate A C N 1`:**
   Take $d = 1$, $n = 1$, $F = \mathbb{Q}$, any $N \ge 2^{20} = 1{,}048{,}576$ (and in particular **every** $N \ge \mathrm{tower}\;9\;(4\cdot 10^9 + 1)$, so even the tower cutoff is satisfied!), $a = N^2 + 1$, $A = B = a + \{1, \dots, N\}$, and
   $$C = \{g^t : 1 \le t \le N\} \subset \mathbb{Q} \quad\text{where } g = N^2 + N + 2.$$
   - *Admissibility:* $\#A = \#B = \#C = N$, $0 \notin A, 0 \notin C$, and $\#(A + B) = 2N - 1 \le N^{3/2}$.
   - *Bijective product:* Every $x \in A$ satisfies $3 \le x \le g - 1 < g$. If $x g^u = y g^v$ with $u > v$, then $x g^{u-v} \ge 3g > y$, impossible; hence $(x, z) = (y, w)$ is the **only** solution to $x z = y w$ on $A \times C$ ($\#(A \cdot C) = N^2$).
   - *Explicit `Certificate A C N 1` witness:* Set $s = 1$, $M = 1$, $\nu \equiv 0$, $\mathrm{pop}\;0 = \{0\}$ ($\#\mathrm{pop} = 1 \le 128$), $\mathrm{marks}\;0\;\_ = \{0\}$, $\mathrm{plus}\;0\;\_ = \{0\}$ ($\#\mathrm{plus} = 1 \le 1$), and $r \equiv 1$. Because $x z = y w \implies w = z$, `compatibleBin A C ν z α ⊆ {z}` has size $\le 1 = r(z)$ for all $z \in C$ and $\alpha$, `shift` holds trivially ($0 = 0 + 0 - 0$), `hfew` has $0 < N$, and `price` reduces to $8 \cdot 128 \cdot N = 1024 N \le N^{3/2} \iff N \ge 2^{20}$.

## 2. CONDITIONAL / PARTIAL / NUMERIC

[`trimmed_product`](../lean_direct/Row19_GM_CellDecoder.lean#L188-L195) assumes trimmed data. Their existence for every admissible input failing the sum alternative remains open.

## 3. HUNCHES & UNEXPLORED BRIDGES

none

## 4. FAILED / REFUTED / NEGATIVE REGISTER

1. **Literal `Row19.Supply` in [Row19_Core_Kernel.lean](../lean_direct/Row19_Core_Kernel.lean#L31-L36)** (`REFUTED`)
   - **Exact Scope:** Kills `Row19.Supply` and any constant-tweaked variant of element-based `Row19.Certificate` ($8P\sum r(z) = \Omega(N^2)$ vs $O(N^{3/2})$). Does **not** refute `ThreeSets`, `ManyTerms`, or `ErdosSzemeredi.Statement`.

The reciprocal example above is recorded in [the correction to the supply hypothesis](../wave-20/ACTIVE_ERRATA.md?plain=1#L405).

## 5. DO-NOT-REDO & KILL CRITERIA

- *Constant or tower-height tuning of `Row19.Certificate` / `Row19.Supply`:* $6N^2$ vs $N^{3/2}$ is an asymptotic $N^{1/2}$ divergence.

The report digest uses 64 zeros in its own field. The record describes this republication.

```yaml
completion_record:
  proved: "[counterexample | independent_audit | universal] The shifted reciprocal example disproves Row19.Supply for d=n=1 over Q at every N above or equal to the stated cutoff."
  open_assumptions: "General existence of trimmed data remains open."
  hunches: "none"
  refuted: "No new refutations"
  do_not_redo: "If a certificate is proposed, test its cost on the shifted reciprocal example before adjusting any constants."
  gate_c_delta: "0/6 anchors, 0/41 files"
  research_leverage: "LOW — Publication of existing results with unchanged review scope."
  audit_needed: "Review any proposed replacement against the exact hypotheses of trimmed_product."
  next_attack: "Check the trimmed hypotheses on the shifted reciprocal example."
  deliverables_sha256:
    report: "attacks/wave-24/row19_supply.md ead358b56b3b64e507affc535d310e3c2dfb0b63567e86b550acbeb33dff2822"
```
