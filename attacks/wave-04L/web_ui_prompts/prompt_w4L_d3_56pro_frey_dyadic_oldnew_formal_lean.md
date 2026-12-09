# Stage-B Wave 4L-d3 (`GPT-5.6-Pro` Lean `4.34.1` Formalization Bundle #11: Frey Dyadic-vs-Odd Dichotomy `B39`, Old/New Smith Reciprocity `B40` & Marked Quartic Detector `B58` with Layer-2 Witnesses)

## 0. Sandbox & Protocol Rules (MANDATORY — Read First!)
1. **Offline Sandbox — NO External Tools or Connectors:** Your sandbox does NOT have `lean`/`lake` installed and has NO outbound internet. **Do NOT attempt to install `elan`/`lean`, run `curl`/`git`, or invoke ANY GitHub connector or external repository action.** Write the complete self-contained Lean `4.34.1` file (`import Mathlib`) to `/mnt/data/Wave14_Frey_Dyadic_OldNew_Formal.lean` and return it as a downloadable file (NO `.zip` bundles!). Our local pinned Lean `4.34.1` + full Mathlib (`d13f23b7`) harness compiles your file immediately.
2. **4-Layer Specification Integrity Protocol (Layer-2 Mandatory Witnesses!):**
   - For **EVERY** custom theorem in Parts A, B, and C, you MUST include BOTH:
     1. **`exists_nontrivial_satisfier`** — a concrete explicit witness proving the hypotheses are jointly satisfiable by a genuinely nontrivial object, AND
     2. **`exists_counterexample_without_key_hyp`** — an explicit counterexample proving that dropping the key hypothesis breaks the conclusion!
   - **NEVER** use `sorry`, `admit`, or custom `axiom`.
   - Include `#print axioms` for EVERY main theorem and witness at the bottom of the file.

## 1. Three Self-Contained Front 2 Verified Theorems to Formalize in `/mnt/data/Wave14_Frey_Dyadic_OldNew_Formal.lean`

### Part A — Frey Dyadic-vs-Odd Asymptotic Dichotomy (`B39` / W2-01)
Let `q a b N m_f : ℕ`, `A : ℕ`, `C : ℝ` (`0 < C`, `5 ≤ q`, `2 ≤ N`) satisfy:
- `hm : m_f = 2 ^ a * b` (dyadic/odd decomposition),
- `ha : a ≤ 2 * q + A` (bounded dyadic-excess hypothesis),
- `hlower : C * (N : ℝ) * (4 : ℝ) ^ q / ((q : ℝ) * Real.log (2 * (N : ℝ))) ≤ (m_f : ℝ)` (period/degree lower bound),
- `hN : 6 * (2 * q + 1) ^ 2 ≤ N`.
Prove:
1. **`frey_odd_part_lower_bound`:**
   `C * (N : ℝ) / ((2 : ℝ) ^ A * (q : ℝ) * Real.log (2 * (N : ℝ))) ≤ (b : ℝ)`!
   - *Clean proof:* Since `2 ^ a ≤ 2 ^ (2 * q + A) = 4 ^ q * 2 ^ A`, we have `(m_f : ℝ) ≤ (4 : ℝ) ^ q * (2 : ℝ) ^ A * (b : ℝ)`; cancelling `(4 : ℝ) ^ q > 0` and dividing by `(2 : ℝ) ^ A > 0` yields the bound immediately!
   - Also prove the elementary monotonicity lemma `x / Real.log (2 * x)` is increasing for `x ≥ 2` (or directly `6 * (2 * q + 1) ^ 2 / Real.log (2 * N) → ∞` when `N ≥ 6 * (2 * q + 1)^2` and `N / Real.log (2 * N) ≥ (6 * (2 * q + 1)^2) / Real.log (12 * (2 * q + 1)^2)` for `N ≥ 6 * (2 * q + 1)^2` since `Real.log (2 * x) / x` decreases on `x ≥ 2`, proving `b` CANNOT stay bounded as `q → ∞` if `a ≤ 2 * q + A`!).
2. **`frey_dichotomy_exists_nontrivial_satisfier`** (explicit witness at `q = 5, A = 0, a = 10, N = 726, C = 1, b = 1000`) AND **`frey_dichotomy_counterexample_without_dyadic_cap`** (dropping `a ≤ 2 * q + A` lets `b = 1` with `a = 2 * q + 100`, breaking any lower bound on `b > 1`!).

### Part B — Old/New Lattice Extension & Smith Reciprocity (`B40` / Brief #1)
Let `m d₁ d₂ : ℕ` satisfy `0 < m`, `0 < d₁`, `0 < d₂`, `d₁ ∣ d₂`, `d₂ ∣ m`.
Model the rank-2 lattice chain `m • ℤ² ⊆ L ⊆ ℤ²` in diagonalized Smith coordinates:
- `L := {(x, y) : ℤ × ℤ | (d₁ : ℤ) ∣ x ∧ (d₂ : ℤ) ∣ y}` (an `AddSubgroup (ℤ × ℤ)`),
- `M := {(x, y) : ℤ × ℤ | (m : ℤ) ∣ x ∧ (m : ℤ) ∣ y}` (an `AddSubgroup (ℤ × ℤ)`, with `M ≤ L`).
Prove:
1. **`old_quotient_equiv`:** `(ℤ × ℤ) ⧸ L ≃+ ZMod d₁ × ZMod d₂` (giving old Smith factors `(d₁, d₂)` and `Nat.card ((ℤ × ℤ) ⧸ L) = d₁ * d₂`!).
2. **`new_quotient_equiv`:** `L ⧸ M.comap L.subtype ≃+ ZMod (m / d₁) × ZMod (m / d₂)` (giving new Smith factors `(m / d₂, m / d₁)` in divisibility order since `d₁ ∣ d₂ ∣ m ⇒ (m / d₂) ∣ (m / d₁)` and exact product `(d₁ * d₂) * ((m / d₂) * (m / d₁)) = m ^ 2`!).
3. **`oldNew_smith_frey_fixtures`:** Explicitly verify the two audited Frey levels:
   - Level `N = 510` (`m = 128`, old `(32, 64)` ⇒ new `(2, 4)`, `32 * 64 * 2 * 4 = 128^2`),
   - Level `N = 32766` (`m = 368640`, old `(160, 640)` ⇒ new `(576, 2304)`, `160 * 640 * 576 * 2304 = 368640^2`)!
4. **`oldNew_exists_nontrivial_satisfier`** (`m = 128, d₁ = 32, d₂ = 64`) AND **`oldNew_counterexample_without_divisibility`** (dropping `d₂ ∣ m` at `m = 12, d₁ = 2, d₂ = 8`: `(d₁ * d₂) * ((m / d₂) * (m / d₁)) = 16 * (1 * 6) = 96 ≠ 144 = m^2`!).

### Part C — Marked Determinant Dyadic Charge & Equal-Depth Quartic Detector `τ(L_r^4) = 6(r^2 - r + 1)^2` (`B58` / `W3-04`)
1. **`marked_det_dyadic_charge`:** For real numbers `D_y E_y h v2 w C rad_gap : ℝ`, if
   `h_comp : D_y + E_y ≥ h + (v2 - w) * Real.log 2 - C - rad_gap` and `h_rad : rad_gap < -Real.log 2`,
   prove **`D_y + E_y > h + (1 + v2 - w) * Real.log 2 - C`**!
   (Include `marked_det_exists_nontrivial_satisfier` and `marked_det_counterexample_without_rad_gap`!)
2. **`quartic_equal_depth_detector`:** Over any commutative ring `R`, define `detTau (r : R) : R := 6 * (r ^ 2 - r + 1) ^ 2`.
   Prove:
   - Exact evaluations in `ℤ`: `detTau (2 : ℤ) = 54` and `detTau (3 : ℤ) = 294`.
   - Exact positivity over `ℝ`: `∀ r : ℝ, (27 : ℝ) / 8 ≤ detTau r` (since `r^2 - r + 1 = (r - 1/2)^2 + 3/4 ≥ 3/4`, so `6 * (r^2 - r + 1)^2 ≥ 6 * 9 / 16 = 27 / 8 > 0` — NEVER vanishes over `ℝ`!).
   - **Mod-7 vanishing witness (`ZMod 7`):** `detTau (3 : ZMod 7) = 0` AND `detTau (5 : ZMod 7) = 0` (proving the 7-adic vanishing phenomenon in `B58`, AND serving as the Layer-2 counterexample showing `detTau r > 0` fails when moving from `ℝ` to `ZMod 7`!).

## 2. Deliverables (NO `.zip` files!)
1. `/mnt/data/Wave14_Frey_Dyadic_OldNew_Formal.lean` — complete, zero-`sorry`, zero-custom-axiom Lean `4.34.1` file proving Parts A, B, and C + ALL Layer-2 witnesses + `#print axioms`.
2. **ALSO include the complete verbatim `.lean` source inside a single fenced ```` ```lean ```` code block directly in your reply** (as a download-proof backup), followed by a brief summary confirming zero `sorry`, all Layer-2 witnesses present, and zero external connectors.
