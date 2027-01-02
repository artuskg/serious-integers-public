# Cleanroom Specification Audit Report — Claim C1 (`wronskian-divisors-five-expansions`)

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

## 1. Packet Integrity and Audit Scope

Staged read-only packet [path withheld] verified against its `SHA256SUMS`:
- `CLAIM.md`: `d8609a3f7a22b6a3833d2957fa9962eeeeffd862c92c06c4d07d623c48f48991`
- `Frozen.lean`: `8833c6bac15abd25f879659136d057487bd642044e7ebaed7281d6670c4ab0b9`
- `TYPES.txt`: `f2181c0be0354d9cb841eef253eb64a084cc900f1da376b0abd1d42930ee98b0`

Question audited: **Does `Frozen.Statement` say what `CLAIM.md` says, no weaker and no narrower?**

Result: **`spec_aligned`**. Every hypothesis, definition, cast, algebraic sign, local order bound, global bound, non-strict slack clause, saturation consequence, and downstream consumer link in `Frozen.lean` (as unfolded in `TYPES.txt`) matches `CLAIM.md` without weakening or narrowing.

---

## 2. Clause-by-Clause Alignment (`CLAIM.md` vs `Frozen.Statement`)

### 2.1 Setup and Hypotheses (`Expansions`, `Hyp`, `chi`)

`CLAIM.md` specifies a projective curve circuit of genus `g`, bundle degree `d > 0`, five generating sections summing to zero in characteristic zero (any four linearly independent, ordinary Wronskian `W_4` of finite order at every point with total Plucker weight `4d + 6(2g - 2)`), support `S` of cardinality `n`, and `chi = 2g - 2 + n`.

In `Frozen.lean` / `TYPES.txt`:
- **Field & characteristic:** `∀ (K P : Type) [Field K] [CharZero K] (x : Expansions K P), Hyp x → ...` captures characteristic zero over any field `K` and geometric point set `P` without extra decidability or finiteness typeclasses on `P`.
- **Genus, degree, support, Euler factor:** `g : ℕ`, `d : ℕ`, `Hyp.positive : 0 < x.d`, `S : Finset P` with `Hyp.support : ∀ p, p ∈ x.S ↔ ∃ i, 0 < x.m p i`, `Hyp.degree : ∀ i, ∑ p ∈ x.S, x.m p i = x.d`, and `chi x : ℤ := 2 * ↑x.g - 2 + ↑x.S.card`.
- **Generating sections & circuit sum-zero relation:**
  - `Hyp.sections : ∀ p i, HasOrder (x.f p i) (x.m p i)` asserts every section expansion at `p` starts at degree `m_i(p)` with nonzero leading coefficient.
  - `Hyp.generates : ∀ p, ∃ i, x.m p i = 0` encodes basepoint-free generation at every point.
  - `Hyp.relation : ∀ p, ∑ i, x.f p i = 0` encodes the 5-term sum-zero relation in the shared local frame at each point `p`.
- **Any four linearly independent & `W_4` Plucker weight:**
  - `Hyp.ordinary : ∀ p, HasOrder (W (x.f p) 4) (x.w p)` asserts `W_4` (omitting index `4`, i.e., the $4 \times 4$ Wronskian of sections `0, 1, 2, 3`) is nonzero of finite order `w(p)` at every `p`.
  - Because `PowerSeries.derivative` is additive and `∑_{r=0}^4 f_r = 0`, replacing column `f_4 = -(f_0 + f_1 + f_2 + f_3)` in `W (x.f p) i` yields the exact identity $W(f(p), i) = (-1)^i W(f(p), 4)$ for all $i \in \mathrm{Fin}\ 5$. Thus `Hyp.ordinary` + `Hyp.relation` automatically implies `HasOrder (W (x.f p) i) (x.w p)` (and $K$-linear independence of the four retained series) for **every** 4-subset, without redundant hypotheses in `Hyp`.
  - Conversely, on any smooth projective curve circuit in characteristic zero (after passing to geometric points), linear independence of any four sections implies $W_4 \neq 0$ as a global section of $L^{\otimes 4} \otimes \omega_C^{\otimes 6}$, so it vanishes only on a finite set (captured by `T : Finset P` with `covers : x.S ⊆ x.T` and `finite : ∀ p ∉ x.T, x.w p = 0`) with total degree `weight : ∑ p ∈ x.T, ↑(x.w p) = 4 * ↑x.d + 6 * (2 * ↑x.g - 2)`. Hence `Hyp` is neither narrower nor weaker than the geometric setup.

### 2.2 Clause 1: Global Bound and Non-Strict Slack

`CLAIM.md`:
> 1. **Global bound and non-strict slack:** `d <= 6 * chi`, with at least one unit of integer slack (`d <= 6 * chi - 1`, or summing >= 1 per non-strict mark) at any non-strict mark.

`Frozen.Statement` asserts:
1. `(∀ p i, D (x.f p) i ≠ 0 ∧ divisorBound x p i ≤ (D (x.f p) i).order)`
2. `(x.d : ℤ) ≤ 6 * chi x`
3. `(∀ p ∈ x.S, ¬ Strict (x.m p) → (x.d : ℤ) + 1 ≤ 6 * chi x ∧ ∀ i, divisorBound x p i + 1 ≤ (D (x.f p) i).order)`

Alignment and equivalence with summed multi-mark slack:
- In `ℤ`, `(x.d : ℤ) + 1 ≤ 6 * chi x` is equivalent to `d <= 6 * chi - 1`.
- Furthermore, `Frozen.Statement` asserts the **local** order slack `divisorBound x p i + 1 ≤ (D (x.f p) i).order` at **every** non-strict mark `p ∈ x.S`. Taking `i = 4`, `Hyp.ordinary` and `Hyp.sections` immediately give `(D (x.f p) 4).order = ↑(x.w p) - ∑_{j < 4} ↑(x.m p j)` in `LaurentSeries K` via `HahnSeries.order` additivity. Summing `(D (x.f p) 4).order ≥ divisorBound x p 4 + 1_{¬Strict(x.m p)}` over `p ∈ x.S` and `↑(x.w p) ≥ 0` over `p ∈ x.T \ x.S`, then substituting `Hyp.degree` ($\sum_{p \in S} m_i(p) = d$) and `Hyp.weight` ($\sum_{p \in T} w(p) = 4d + 6(2g - 2)$), yields:
  $$4d + 6(2g - 2) \ge 5d - 6|S| + \#\{p \in S \mid \neg \mathrm{Strict}(m(p))\} \iff d + \#\{p \in S \mid \neg \mathrm{Strict}(m(p))\} \le 6\chi.$$
  Thus `Frozen.Statement` (without any auxiliary Wronskian calculus beyond its own statement and `Hyp`) **logically entails** the summed $\ge 1$-per-non-strict-mark global bound. `Frozen.Statement` is not weaker even when multiple non-strict marks occur.

### 2.3 Clause 2: Equality Divisor and Strict Rows

`CLAIM.md`:
> 2. **Equality divisor and strict rows:** At equality `d = 6 * chi`, every mark is strict, and every normalized Wronskian differential `D_i` has divisor `sum_{P in S} (m_i(P) - 6)[P]` (i.e., exact order `m_i(P) - 6` at every mark `P in S` and zero outside `S`).

`Frozen.Statement` asserts under `(x.d : ℤ) = 6 * chi x`:
- `(∀ p i, (D (x.f p) i).order = divisorBound x p i)` where `divisorBound x p i = if p ∈ x.S then (x.m p i : ℤ) - 6 else 0` — exact order `m_i(P) - 6` on `S` and `0` outside `S` for all `p : P` and `i : Fin 5` (noting `Hyp.finite` forces `w(p) = 0` outside `T` while `d = 6 * chi` forces `w(p) = 0` on `T \ S`).
- `(∀ p ∈ x.S, Strict (x.m p))` where `Strict m := ∃ a b c, 0 < a ∧ a < b ∧ b < c ∧ (List.ofFn m).Perm [0, 0, a, b, c]`. Since `generates` and `relation` force at least two vanishing orders at any point to be `0`, a mark has four distinct retained orders upon omitting a unit section iff its 5-tuple of orders is a permutation of `[0, 0, a, b, c]` with `0 < a < b < c`.
- `∀ p ∈ x.S, ∀ i, x.m p i = 0 → (D (x.f p) i).coeff (-6) ≠ 0`.

### 2.4 Clause 3: Signed Vandermonde Leading Coefficient

`CLAIM.md`:
> 3. **Signed Vandermonde leading coefficient:** For an omitted unit section at a mark, the leading coefficient at order `-6` of the normalized Wronskian differential is the signed Vandermonde of the other four orders.

`Frozen.Statement` asserts:
- `(∀ p ∈ x.S, ∀ i, x.m p i = 0 → (D (x.f p) i).coeff (-6) = signedV K (x.m p) i)`.
- Here `x.m p i = 0` characterizes a unit section $f_i(p) \in K[[z]]^\times$ under `Hyp.sections`.
- Both `W f i`, the denominator `∏ j : Fin 4, f (i.succAbove j)`, and `signedV K m i = ∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, ((m (i.succAbove k) : K) - m (i.succAbove j))` retain the other four indices in identical increasing index order `i.succAbove 0 < ... < i.succAbove 3`. Writing $g_j(z) = c_j z^{n_j}(1 + O(z))$, the leading coefficients $\prod_{j=0}^3 c_j$ and powers $z^{\sum n_j}$ cancel between numerator and denominator of `D`, leaving $z^{-6}(\det((n_j)_k)_{k,j} + O(z)) = z^{-6}(\prod_{0 \le j < k \le 3}(n_k - n_j) + O(z))$. Thus `coeff (-6)` equals `signedV K (x.m p) i` with exact sign and no missing factorial or cofactor factor.

---

## 3. Adversarial Attack Vector Audit

1. **Casts and Truncated Subtraction / Division (`TYPES.txt` verification):**
   - `chi`: `fun {K P} [Field K] x => 2 * ↑x.g - 2 + ↑x.S.card : ℤ` — `x.g` and `x.S.card` are cast to `ℤ` *before* subtracting `2`. No `ℕ` truncation at `g = 0` (where `2 * ↑x.g - 2 = -2`).
   - `divisorBound`: `if p ∈ x.S then ↑(x.m p i) - 6 else 0 : ℤ` — `x.m p i` is cast to `ℤ` *before* subtracting `6` (e.g., yielding `-6 : ℤ` when `m_i(p) = 0`).
   - `Hyp.weight`: `∑ p ∈ x.T, ↑(x.w p) = 4 * ↑x.d + 6 * (2 * ↑x.g - 2)` in `ℤ` — cast before `- 2`; actively exercised by `g = 0` in `good` (`4*3 + 6*(-2) = 0`) and `edge` (`4*6 + 6*(-2) = 12`).
   - `signedV`: `∏ j, ∏ k > j, (↑(m (i.succAbove k)) - ↑(m (i.succAbove j))) : K` — `ℕ → K` cast occurs *inside* each term before `-`; takes negative values in `K` (`-540`, `-12` in `Frozen.boundary`).
   - **Division & Junk Values:** Zero integer divisions (`/` on `ℕ` or `ℤ`) appear anywhere. In `D`, `/` is field division in `LaurentSeries K = HahnSeries ℤ K`; `Hyp.sections` ensures every `x.f p j ≠ 0`, and `HahnSeries.ofPowerSeries ℤ K` is an injective ring morphism, so the denominator product is always nonzero. In Mathlib, `HahnSeries.order 0 = 0`, which could otherwise spoof order bounds if `D` vanished; `Frozen.Statement` explicitly includes `∀ p i, D (x.f p) i ≠ 0` as its first conjunct, neutralizing the zero-series junk value everywhere (including in the `d = 6 * chi` equality branch).

2. **Quantifier Order, Implicit Typeclasses, and Uniformity of Constants:**
   - Typeclasses are `[Field K] [CharZero K]` only; `open scoped Classical` avoids any implicit `[DecidableEq P]` or `[Fintype P]` restriction, permitting uncountable point types such as `Option ℂ`.
   - `Hyp.generates` orders quantifiers as `∀ p, ∃ i, x.m p i = 0` (pointwise generation, not a single globally nowhere-vanishing section which would force `d = 0`).
   - `Strict (x.m p)` places `∃ a b c` inside `∀ p ∈ x.S`, allowing distinct strict order triples at different marks (exercised by `edge`: `[1,3,6]` and `[2,3,5]`).
   - All numerical constants (`4`, `6`, `-6`, `30`) are fixed exact integers with no hidden existential slack constants.

3. **Vacuous Hypotheses and Definition Unfolding:**
   - Every definition in `TYPES.txt` (`HasOrder`, `W`, `D`, `signedV`, `Row`, `Strict`, `Expansions`, `chi`, `divisorBound`, `Hyp`, `Statement`, `Consumer`) unfolds directly to its transparent algebraic object with no hidden weakening, trivialization, or custom axioms (`sorry`-free).
   - Non-vacuity of `Hyp` with positive `chi`, positive `d`, off-support points, a strict mark, and a non-strict mark is kernel-proved by `Frozen.satisfier` (`Frozen.good`).
   - Non-vacuity of the saturation antecedent `Hyp x ∧ (x.d : ℤ) = 6 * chi x` is kernel-proved by `Frozen.boundary` (`Frozen.edge`).
   - `Hyp.positive` (`0 < x.d`) combined with `Hyp.degree` (`∑ p ∈ x.S, x.m p i = x.d`) rules out empty `S` or empty `P`.

4. **Downstream Consumer and Adapter (`Frozen.Consumer`, `Frozen.adapter`):**
   - `Frozen.adapter : Frozen.Statement → Frozen.Consumer` is kernel-checked in `Frozen.lean`.
   - `Frozen.Consumer` genuinely consumes all saturation outputs of `Frozen.Statement`:
     1. Existence of strict-row functions `a, b, c : P → ℕ` on `S` whose total nonzero order sum equals `30 * chi x` ($5d = 30\chi$);
     2. Nonvanishing constant term `(D (x.f p) 4).coeff 0 ≠ 0` at every non-mark `p ∉ x.S` (driven by `D ≠ 0`, `order = 0`, and `HahnSeries.coeff_order_eq_zero`);
     3. Logarithmic-frame order shift `(D (x.f p) 4).order + 6 = (x.m p 4 : ℤ)` at every mark `p ∈ x.S`;
     4. Nonzero signed Vandermonde identification `(D (x.f p) 4).coeff (-6) = signedV K (x.m p) 4 ≠ 0` whenever `p ∈ x.S` and `x.m p 4 = 0`.

---

## 4. Independent Python Verification (`verify_spec.py` / `verify_spec.log`)

An exact rational (`fractions.Fraction`) truncated power/Laurent series test suite (`verify_spec.py`, containing zero `assert` statements) was executed under both `SI_BLIND_WORKER=1 nice -n 19 python3 -B` and `SI_BLIND_WORKER=1 nice -n 19 python3 -B -O` (logged in `verify_spec.log`):

1. **Given Satisfier (`Frozen.good`):** Cubics $1, 3X, 3X^2, X^3, -(1+X)^3$ on $\mathbb{P}^1$ ($g=0, d=3, S=T=\{\infty, 0, -1\}, \chi=1, 6\chi=6$). Verified all 10 `Hyp` fields across marks and off-support points ($t \in \{1, 2, -2, 1/2\}$), `NontrivialCase` (strict marks at $\infty, 0$ with row $(1,2,3)$; non-strict mark at $-1$ with orders $[0,0,0,0,3]$), and all `Statement` conclusions (local order slack at $-1$ is $+3 \ge +1$; global slack $6\chi - d = 3 \ge 1$; `coeff(-6)` equals `12`, `-12`, and `0` matching `signedV`).
2. **Given Excluded Case (`Frozen.bad`) & Relation-Drop Probe:** Reversing the sign of $f_4$ in `good` satisfies all 9 non-relation `Hyp` fields while failing `Hyp.relation` ($\sum_i \mathrm{coeff}_0(f_i(0)) = 2 \neq 0$). In addition, an adversarial probe modifying `edge` at mark `0` by setting $f_4 = +1 = f_3$ (still order `0`, leaving $W_4$ unchanged) satisfies all 9 non-relation `Hyp` fields while collapsing $W(f(0), 0) = 0$ and $D(f(0), 0) = 0$, proving `Hyp.relation` is indispensable to `Frozen.Statement`.
3. **Given Boundary Case (`Frozen.edge` & off-support extension):** Verified `g = 0, d = 6 = 6 * chi` ($\chi = 1, |S| = 3$), $W_4(p) = [-540, 540, 180]_p z^4$, all `Frozen.boundary` identities (`coeff(-6) = signedV = -540` at `p = 0, i = 4`, etc.), and all `Statement` and `Consumer` conclusions (including off-support `coeff(0) ≠ 0` when extended by a non-mark point $p = 3 \notin T$ with $w(3) = 0$).
4. **Own Instance 1 (Global $\mathbb{Q}$-split $\mathbb{P}^1$ circuit with 7 non-strict marks):**
   $$78 + 14X^3 - (X - 1)^3 - 7(X + 1)^3 - 6(X - 2)(X + 2)(X - 3) = 0$$
   on $\mathbb{P}^1$ ($g = 0, d = 3, S = T = \{\infty, 0, 1, -1, 2, -2, 3\}, |S| = 7, \chi = 5, 6\chi = 30$). All 7 marks are non-strict (4 triple zeros of local slack $3$ and 3 simple zeros of local slack $5$); verified `Hyp`, per-mark local order slack, and summed multi-mark slack $6\chi - d = 27 = 4 \cdot 3 + 3 \cdot 5 \ge 7$.
5. **Own Instance 2 (Higher genus $g = 1$ with $S \subsetneq T \subsetneq P$):** $g = 1, d = 6, S = \{0,1,2\} \subsetneq T = \{0,1,2,3\} \subsetneq P = \{0,1,2,3,4\}$ ($\chi = 3, 6\chi = 18$). Every mark in $S$ is strict ($w(0)=w(1)=w(2)=4$), while $p = 3 \in T \setminus S$ carries extra Wronskian ramification $w(3) = 12$ among 5 unit sections summing to zero, and $p = 4 \notin T$ has $w(4) = 0$. Verified all `Hyp` and `Statement` clauses ($6\chi - d = 12 = w(3)$).
