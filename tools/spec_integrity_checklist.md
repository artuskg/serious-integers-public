# Specification Integrity Checklist & Prompt Clauses (`tools/spec_integrity_checklist.md`)

Persistent operational standard (user-approved 2026-12-09) preventing specification drift, vacuous predicates, and tautological Lean wrappers across all Stage-B Lean 4.34.1 runs and cross-family audits.

## 1. Mandatory Prompt Block for Direct Archive-Importing Lean Proofs (`[lean-direct]`)

Include verbatim in every Pro (`GPT-6-Pro` / `GPT-5.6-Pro`) prompt proving consequences of or implications between `statements_only/` files:

```markdown
### Strict Specification Integrity & Formal Verification Rules
1. **Direct Archive Imports ONLY:** Place the exact, byte-for-byte unmodified archived `statements_only/statements_only/*.lean` files into your Lake project and `import` them directly. Do NOT edit a single character of those files, and do NOT re-declare simplified or standalone copies of `Statement` or its definitions.
2. **Zero `sorryAx` & Zero Custom Axioms:** Never reference `Foo.statement` (which is a `sorry` placeholder). Take `h : Foo.Statement` as an explicit hypothesis so `#print axioms` on every exported theorem contains ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
3. **Mandatory Non-Vacuity & Falsifiability Witnesses (for any custom structure/predicate):** If you introduce any custom structure or predicate not already in `statements_only/`, you MUST prove two companion theorems in the same `.lean` file:
   - `exists_nontrivial_satisfier`: exhibits a concrete nontrivial instance satisfying all hypotheses.
   - `exists_counterexample_without_key_hyp`: exhibits a concrete bad instance (e.g., zero/trivial weight, pole-bearing Euler product, nonsmooth partner, non-Hecke ratio) refuting the predicate when the key hypothesis is dropped.
4. **Locked Interface Compliance (when a pre-dispatch `.lean` stub is supplied):** Import and satisfy the locked signature-only stub verbatim without weakening any hypothesis or conclusion.
5. **Individual Downloads ONLY & Zero External Connectors:** Output individual `.lean`, `.setup.json`, and `.md` files only (NO `.zip` bundles), and **NEVER** invoke any GitHub connector, external tool, PR, branch, or remote repository action.
```

## 2. Two-Gate Cross-Family Specification Review Workflow

### Gate A — Pre-Dispatch Spec Lock (New Non-Archive Lean Targets)
- **Author separation:** Never have the same model family both author a new custom Lean specification and prove it.
  - When `GPT-6-Pro` / `GPT-5.6-Pro` will prove a new formal target, **Carbon** or **Fable** authors the signature-only `.lean` interface stub (`def`s + exact `theorem` type + falsifiability checks, zero proof).
  - When **Carbon** or **Fable** designs a new formal target, **Astra 6.2 max** reviews/locks the `.lean` stub.
- **Verification before dispatch:** Confirm the stub type-checks on pinned Lean 4.34.1 + Mathlib with only the target theorem body left as a stub signature (not shipped as a theorem claim).

### Gate B — Post-Compile Adversarial Spec Attack
1. **Astra 6.2 max (Compile + Axiom + Adversarial Vacuity Attack):**
   - Compile the returned `.lean` file **unchanged** on pinned Lean 4.34.1 + Mathlib (`0` errors, `#print axioms` transcript across 100% of theorems).
   - Actively try to break the formalization via scratch Lean proofs: check whether a zero/trivial witness satisfies the predicate, whether a hypothesis is tautologically equivalent to the conclusion, or whether a quantifier accidentally permits degenerate/nonsmooth witnesses.
2. **Carbon (Math-to-Lean Specification Alignment Audit):**
   - Compare every typed Lean statement line-by-line against the prose theorem, Python verifier, and mathematical intent; flag any dropped hypothesis (e.g., Hecke-ratio, ramified prime, regular locus, positivity/normalization) or gap between what Lean proved and what prose claims.
3. **Fable 5.2 max (Core-Wall Circularity Audit):**
   - Audit the highest-stakes front-wide specifications to ensure no hidden circularity or missed structural escape invalidates the target statement.

## 3. Wiki Promotion Tagging Criteria (`wiki/PROTOCOL.md`)

- **`[lean-direct]`:** Compiled unchanged on pinned Lean 4.34.1 + Mathlib, `#print axioms` shows only standard axioms (`0` `sorryAx`, `0` custom axioms), imports unmodified `statements_only/` modules or a Gate-A cross-family locked stub verbatim, AND passed Gate-B adversarial vacuity + Math-to-Lean alignment review.
- **`[lean-helper]`:** Compiled unchanged with clean `#print axioms` on standalone helper structures/lemmas; the full mathematical bridge to the archive or prose theorem rests on audited prose/Python/SymPy rather than direct `statements_only` Lean types.

## 4. Local Lean 4.34.1 Direct-Import & Context-Package Toolkit (`tools/lean_4341_toolkit.py`)

Use `tools/lean_4341_toolkit.py` to eliminate blind Mathlib guessing in both `GPT-5.6-Pro` (offline sandbox) and `GPT-6-Pro`:
- **Precompile unmodified `statements_only` modules once (SHA-256 verified):**
  `python3 tools/lean_4341_toolkit.py init-statements --modules Mod1 Mod2 ...` (or `--all`)
- **Build a `<150 KB` pre-dispatch context package (with automatic cross-file duplicate-definition diffs + compiler-verified `#check` types):**
  `python3 tools/lean_4341_toolkit.py pack --slug <slug> --modules Mod1 Mod2 --keywords ... --check-symbols ... --offline-sandbox --out <path>`
- **Compile a returned `.lean` file unchanged, run `#print axioms` + exact `--expect-theorem` type verification, or auto-generate a Turn-2 repair prompt with matching Mathlib `v4.34.1` signatures:**
  `python3 tools/lean_4341_toolkit.py compile <file.lean> --timeout 120 --expect-theorem "thm : ExactType"`
