# How we work with AI and Lean

We start with an [exact Lean statement](statements_only/statements_only/) and work backwards. Which hypotheses prevent counterexamples? Can another statement supply the missing estimate, with the same constants and quantifiers? An AI model can suggest a construction or look for a flaw. A different model can challenge it. The useful output is the argument someone else can inspect.

## Try it in a fresh chat

If you have access to an AI assistant, you can try this in an ordinary chat. No API key, code or repository access is needed. For a first pass, give the model only the problem. Here’s one from the four-term equation.

```text
Work from the following data alone. Let λ^4 = 2, i^2 = -1,
A^2 = -λ + iλ√46/2, B^2 = i/λ and F = Q(λ,i,√46,A,B).
Take the smooth genus-one curve E in projective space over F given by
  x0² + x2² = -λ x1 x3
  x1² + x3² = -λ x0 x2.
Take O = (B : 1 : iB : 0) as origin and P = (A : 1 : -5/(λA) : 2).

Check both points. Can you prove P has infinite order over this fixed
field? Try t = x3 and w = (x0² - x2²)/(iλ) on the chart x1 = 1.
Track the image of O under every map. If you use a rational torsion
criterion, state the curve and point to which it applies. Show exact
arithmetic. If you get stuck, give the first unresolved step.
```

Open a second fresh chat. Paste the problem and the proposed proof without any verdict. Ask for a focused check.

```text
Look for the first invalid inference in this proof. Recompute the
images of P and O. Does the map preserve the origin? Does the argument
ever enlarge the number field as it takes multiples? Either exhibit
a gap with a calculation, or identify exactly which steps you verified.
```

Now [compare the project’s solution](notes/why-eight.md#why-one-number-field-suffices). A map of elliptic curves can send the origin to a nonzero point. Check what happens after translating by that point’s negative. You can [test the doubling step](REPRODUCE.md#why-eight) separately.

For a new problem, take one item from [open questions](QUESTIONS.md) or [verification requests](VERIFY.md). Replace the example with the exact definitions and one local goal. Follow a promising answer far enough to check one identity, locate a cited theorem, or pin down a missing assumption. [Send that finding](CONTRIBUTING.md) with a sentence about what you and the model each did.

## How to read the evidence

| Evidence | What to check |
| --- | --- |
| Paper argument | Follow the deductions and cited results. Flag every assumption. A bound with an unspecified constant may fall short of the printed one. |
| Exact computation | Rerun the calculation. Check the mathematical argument that the cases searched cover the claim. |
| Lean proof | Read the type, hypotheses and axiom report. A proof of an implication leaves its premises to be established. See the [Lean guide](LEAN.md). |
| AI review | Some research notes call agreement across model families “Cross-Family Verified”. This records an internal check. Models can share the same mistake. |
| Independent review | Look for the precise step, revision and reasoning a reviewer checked. Reproducing a script and deriving its result independently are different contributions. |

The [status table](STATUS.md) records the scope of each result and its external inputs. The [research index](wiki/INDEX.md) includes earlier attempts. Check the [errata](attacks/wave-20/ACTIVE_ERRATA.md) before reusing one. A useful example is the [septic calculation](REPRODUCE.md#the-fermat-septic), where a second computation exposed the difference between rational and integral generation.
