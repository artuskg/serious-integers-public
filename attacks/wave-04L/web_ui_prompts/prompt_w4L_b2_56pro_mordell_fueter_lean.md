# Stage-B Wave 4L-b2 (`GPT-5.6-Pro` `[lean-direct]` Bundle #2: `R2` + `R8`-Diophantine + `Joint` + `FueterPolya` `B35`/`B66`)

## 0. Sandbox & Protocol Rules (MANDATORY — Read First!)
1. **Offline Sandbox — NO External Tools or Connectors:** Your sandbox does NOT have `lean`/`lake` installed and has NO outbound internet. **Do NOT attempt to install `elan`/`lean`, run `curl`/`git`, or invoke ANY GitHub connector or external repository action.** Read the attached `statements_only.tar` locally, write the complete self-contained `.lean` file to `/mnt/data/DirectArrow_Mordell_Fueter.lean`, and return it as a downloadable file (NO `.zip` bundles!). Our local pinned Lean `4.34.1` + full Mathlib (`d13f23b7`) harness will compile your file unchanged and send exact compiler diagnostics if a Turn-2 polish is needed.
2. **Zero Spec Drift (`[lean-direct]`):** Import the unmodified archive modules verbatim:
   ```lean
   import EffectiveMordell
   import MordellPlaneCurves
   import FueterPolyaExplicit
   import FueterPolyaConjecture
   ```
   - **NEVER** re-declare or alter any archive `Statement` type.
   - **NEVER** reference any `Foo.statement` (`sorry` placeholder), `sorry`, `admit`, or custom `axiom`.
   - Avoid `whnf` blowup: **NEVER** unfold giant towers (`tower 6 421`, `constantZero`, `termsConst`) by `decide`/`norm_num`/`rfl`! Prove symbolic lower bounds step-by-step on abstract tower functions!
   - Include `#print axioms` for all 5 top-level target theorems at the bottom of the file.

## 1. Gate-A Locked Target Signatures (ALL FIVE MUST APPEAR VERBATIM AT TOP LEVEL)

```lean
theorem effectiveMordell_implies_mordellPlaneCurves :
    EffectiveMordell.Statement → MordellPlaneCurves.Statement

theorem mordellPlaneCurves_implies_effectiveMordell_plane :
    MordellPlaneCurves.Statement → EffectiveMordell.Arithmetic.CurveHeights.Plane

theorem effectiveMordell_implies_jointStatement :
    EffectiveMordell.Statement → EffectiveMordell.JointStatement

theorem fueterPolya_termsConst_ge_tower6_421 :
    (fun x : ℕ => 2 ^ x)^[6] 421 ≤
      24 + 2 * FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst

theorem fueterPolyaExplicit_implies_ratInjective :
    FueterPolyaExplicit.Statement →
    FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective
      (24 + 2 * FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst)
```

## 2. Exact Proof Blueprints (Verified Against the Attached TAR)

### Targets 1–3 (`R2`, Diophantine Half of `R8`, and `JointStatement`)
Read `EffectiveMordell.lean` and `MordellPlaneCurves.lean` from `statements_only.tar`.
- Verify that `AbcStatement.absoluteLogHeight`, `Arithmetic.PlaneModel.Place`, `Genus`, and `HasLargeHeight` are definitionally equal (`rfl`) across the two namespaces! (Check carefully whether `Place` is a subtype `def` — if `EffectiveMordell.Arithmetic.PlaneModel.Place Ω` and `MordellPlaneCurves.Arithmetic.PlaneModel.Place Ω` are definitionally equal, `rfl` transports `HasLargeHeight` instantly; if not, prove an explicit `iff` lemma!)
- **`effectiveMordell_implies_mordellPlaneCurves` (`R2`):** Unfold `MordellPlaneCurves.Statement` and `mordell_height_max_le`. Given `x y : K` with `MvPolynomial.eval ![x, y] G = 0`, apply `h.1 (Module.finrank ℚ K) δ K i G η rfl hδ hG_transport hη ![x, y] hev` at `j = 0` and `j = 1`, then close with `max_le`!
- **`mordellPlaneCurves_implies_effectiveMordell_plane` (`R8` Diophantine converse):** Given `P : Fin 2 → K` and `hd : Module.finrank ℚ K = d`, rewrite `![P 0, P 1] = P` (via `funext j; fin_cases j <;> rfl`), apply `h δ K i G H hδ hG_transport hH (P 0) (P 1) hev'`, and extract `P 0` / `P 1` via `le_max_left` / `le_max_right` (and rewrite `hd`)!
- **`effectiveMordell_implies_jointStatement`:** Combine `h.1` (`Plane`) and `h.2` (`PlaneGenus`): `HasModel (MvPolynomial.map i G)` implies `HasLargeHeight (MvPolynomial.map i G)` via `(h.2 _).mpr`, then apply `h.1`!

### Targets 4–5 (`FueterPolya` Tower Lower Bound `B35`/`B66` + `RatInjective` Transfer)
Read `FueterPolyaExplicit.lean` and `FueterPolyaConjecture.lean` from `statements_only.tar` completely!
- Define a local helper `def pow2Tower : ℕ → ℕ → ℕ | 0, x => x | k + 1, x => 2 ^ pow2Tower k x` and prove `pow2Tower_eq_iterate (k x : ℕ) : pow2Tower k x = (fun n : ℕ => 2 ^ n)^[k] x` (using `Function.iterate_succ_apply'`).
- Prove monotonicity lemmas `pow2Tower_mono_right` (`x ≤ y → pow2Tower k x ≤ pow2Tower k y`) and `pow2Tower_mono_left` (`k ≤ m → pow2Tower k x ≤ pow2Tower m x`, using `n ≤ 2 ^ n` = `Nat.lt_two_pow_self.le`).
- Unfold `FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst` CAREFULLY (keeping `2 ^ ...` symbolic so Lean NEVER evaluates a huge power!):
  - Notice `termsConst = subspaceConstant 2 1 0 + subspaceConstant 3 1 0 ≥ subspaceConstant 2 1 0` (even `A 2 1 0` alone is already `≥ tower 9 ...`!).
  - Trace just ONE single positive summand inside `kappa40 → kappa39 → kappa38 → kappa37 → kappa41 → kappa30 → kappa29 → kappa31 → constantZero → derivativeConstant → constantH → constantC → constantM → auxiliaryConstant`!
  - Specifically, look at `FueterPolyaConjecture.lean`:
    - `auxiliaryConstant m = 2 ^ 2 ^ (100000 * m + 100000)` is ALREADY a height-2 tower!
    - `constantZero k = constantH (constantC (constantM comparisonConstantDiagonal auxiliaryConstant)) k` ALREADY exceeds `pow2Tower 6 421` for ANY `k ≥ 1`! Let's check the exact tower depth in `FueterPolyaConjecture.lean`! Even better: `constantC F k ≥ F (constantSizeC k)` where `constantSizeC k = 2 ^ 2 ^ 2 ^ (k + 4)` (height 3!) and `constantM D P m = P (2 * m * D (20 * m ^ 4))` applies `P = auxiliaryConstant` (height 2) on top of `constantSizeC k` (height 3) = **height 5**, and `constantZero k` evaluates `constantC` at `1000 * k ^ 8` (where `k ≥ 1 ⇒ 1000 * k ^ 8 ≥ 1000 ≥ 421`!), and then `kappa31` / `kappa29` / `kappa30` adds **more** `2 ^ ...` layers (at least height 6–9)!
    - Prove a clean symbolic chain of `≤` inequalities (NEVER `norm_num` on a power tower!) establishing `pow2Tower 6 421 ≤ 24 + 2 * termsConst`!
- **`fueterPolyaExplicit_implies_ratInjective`:**
  - Unfold `FueterPolyaExplicit.Statement`, `InjectiveFrom`, and `RatInjective`.
  - Given `n : ℕ`, `hn : Odd n`, `hgt : 24 + 2 * termsConst < n`: by `fueterPolya_termsConst_ge_tower6_421`, we have `(fun x => 2 ^ x)^[6] 421 ≤ n`, so `h n hn hle` immediately gives `Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n`!

## 3. Compiler-Verified Mathlib `v4.34.1` Signatures (Live `#check` Output)

```lean
@MvPolynomial.eval_map : ∀ {R : Type u_1} {S₁ : Type u_2} {σ : Type u_3} [inst : CommSemiring R]
  [inst_1 : CommSemiring S₁] (f : R →+* S₁) (g : σ → S₁) (p : MvPolynomial σ R),
  (MvPolynomial.eval g) ((MvPolynomial.map f) p) = MvPolynomial.eval₂ f g p
@Fin.forall_fin_two : ∀ {p : Fin 2 → Prop}, (∀ (i : Fin 2), p i) ↔ p 0 ∧ p 1
@max_le : ∀ {α : Type u_1} [inst : LinearOrder α] {a b c : α}, a ≤ c → b ≤ c → max a b ≤ c
@Nat.pow_le_pow_right : ∀ {n : ℕ}, n > 0 → ∀ {i j : ℕ}, i ≤ j → n ^ i ≤ n ^ j
@Function.iterate_succ_apply' : ∀ {α : Type u_1} (f : α → α) (n : ℕ) (x : α), f^[n.succ] x = f (f^[n] x)
```

## 4. Deliverables (NO `.zip` files!)
1. `/mnt/data/DirectArrow_Mordell_Fueter.lean` — complete, self-contained, zero-`sorry`, zero-custom-axiom Lean `4.34.1` file proving all 5 locked top-level theorems + `#print axioms`.
2. Short summary in your reply confirming exact symbolic tower chain and zero external connectors.
