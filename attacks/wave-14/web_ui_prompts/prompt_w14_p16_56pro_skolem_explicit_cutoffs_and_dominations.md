# W14-P16 · Can effective sign information meet the two printed Skolem cutoffs?

Use the attached statements-only TAR at `b10e530`. Inclusive line references use the member basenames.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Inspect Module 73 `DirectArrow_W10_SkolemPositivity_SkolemProblem.lean:1178-1220`, `DirectArrow_W10_SkolemPositivity_SkolemProblem.lean:1224-1256` and `DirectArrow_W10_SkolemPositivity_SkolemProblem.lean:1259-1277` verbatim. It already obtains clauses 1,2,4,5 of the seven-clause target literally and 3,6,7 with computable witnesses in place of the prescribed thresholds. Its exact interface for the three missing clauses follows.

```lean
theorem skolemPositivity_explicit_of_dominations
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    {Nf : ℕ → ℕ → ℕ} (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf)
    {N0 N1 : ℕ → ℕ → ℕ}
    (hD : SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyWith
      (fun _ β Q => SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass β Q ∨
        SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass β Q) N0 N1)
    (hdom : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant)
    (h1 : ∀ k H j : ℕ, j ≤ k →
      SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod j * (Nf j H + 1) + (k - j) +
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod k ≤
          SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit k H)
    (h2 : ∀ k H : ℕ,
      SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod k * (N0 k H + N1 k H + 1) ≤
        SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit k H) :
    SkolemProblem.Arithmetic.Roth.Subspace.skolemBound_explicit ∧
    SkolemProblem.Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit ∧
    SkolemProblem.Arithmetic.Roth.Subspace.positivity_explicit := by
  obtain ⟨hb, hp⟩ := explicit_zeros_of_domination hE hS h1
  exact ⟨hb, hp, positivity_mono (positivity_core hE hD hdom) h2⟩

```

```lean
theorem skolemProblem_statement_iff_three :
    SkolemProblem.Statement ↔
      skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit := by
  constructor
  · intro h
    exact ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · rintro ⟨hb, hp, hpos⟩
    have hZ := skolemZeroSet_of_computable_periodic skolemExplicit_primrec.to_comp hp
    exact ⟨skolemDecidable_of_zeroSet hZ, hZ, hb, skolemExplicit_primrec.to_comp,
      positivityDecision_of_finite hpos.2, hp, hpos⟩

```

1. Let $P(k)=((2k!)^{k!+1})!$. Distinguish the period $P$, `skolemExplicit` (a fixed expression with $F,P,R,T$), and `signsExplicit` (seven iterations of $x\mapsto2^x$ at $k!+H+490$). Retain all guards: the Skolem zero claims include nonsimple recurrences, the sign thresholds are asserted for simple recurrences with nonzero constant term, and zero-periodicity uses strict cutoffs. Track order loss from stripping zero roots and $j\le k$ in the first domination. Give a table of all seven exact receiver clauses. See `SkolemProblem.lean:20-37`, `SkolemProblem.lean:47-72`, `SkolemProblem.lean:84-108`, `SkolemProblem.lean:114-130` and `SkolemProblem.lean:164-179`.
2. From `SkolemPositivity.lean:111-143`, `SkolemPositivity.lean:155-173` and `SkolemPositivity.lean:201-211`, compare two readings: obtaining some computable $N_f,N_0,N_1$, and constructing admissible witnesses satisfying **both** module inequalities. An inflated valid sign threshold refutes an assertion about every witness; it cannot refute the existence of a sufficiently small witness. Try minimal thresholds, give a terminating method or separate the order-theoretic minimum from computability, and bound the particular thresholds by the printed cutoffs. A seven-level tower outruns many named functions but need not dominate an arbitrary total computable function.
3. First solve a nontrivial quantitative subclass. For a second-order recurrence with distinct nonzero positive integer roots $a>b$, express it as $(A a^n+B b^n)/(a-b)$ with integer coefficients from the inputs. Bound a real crossing and an integer zero in terms of the archive height $H$, and hence verify the applicable inequalities in 3,6,7 for that class. Contrast $2^n-2^{12}$, $(-1)^n-1$, and $n-12$ (repeated root). Handle identically zero modes. Then try the general oscillatory case: use `EffectiveSubspace.lean:33-40` and `EffectiveSubspace.lean:50-73` to produce actual bounded independent local frames for exponential-polynomial evaluations, a strict height threshold, and a terminating dimension drop despite the exceptional normal depending on the point. Track the bounds through class periods and polynomial multiplicities as symbolic inequalities; do not materialize huge towers.
4. Decide two distinct arrows: positivity alone, and positivity together with the effective subspace premise. Give the exact domination hypotheses still needed or an arithmetic obstruction to the estimate you propose. Combining the three literal clauses yields the complete receiver by Module 73. In the frozen graph both named premises already belong to the 31 generating inputs, and there is no existing rule deriving `SkolemProblem` from the other 30. Report a possible 31→30 reduction only on the graph and at the proof level actually justified.

## Python 3.12 + SymPy starter

```python
from sympy import Poly, Symbol, factor
x = Symbol("x")
examples = [(3,-2,lambda n:2**n-2**12),
            (0,1,lambda n:(-1)**n-1),
            (2,-1,lambda n:n-12)]
for u,v,seq in examples:
    poly = Poly(x*x-u*x-v,x)
    assert all(seq(n+2)==u*seq(n+1)+v*seq(n) for n in range(32))
    zeros = [n for n in range(25) if seq(n)==0]
    print(factor(poly.as_expr()),"simple",poly.gcd(poly.diff()).degree()==0,"zeros in window",zeros)
a,b = 2,1
seq = examples[0][2]
A,B = seq(1)-b*seq(0), a*seq(0)-seq(1)
assert all((a-b)*seq(n)==A*a**n+B*b**n for n in range(20))
assert A == 1 and B == -4096 and seq(12)==0
```

Return a seven-row clause matrix, both domination proofs or the first failed inequality, the proved recurrence subclasses, and distinct verdicts for the two full-file implications. Label Lean replay independently of a paper proof.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
