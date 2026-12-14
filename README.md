# Serious Integers

**Can one theory of the integers explain all [41 number-theory statements](statements_only/statements_only/) in Levent Alpöge’s Lean archive?** They range from the size of solutions to polynomial equations to the zeros of zeta functions. We work backwards from their precise hypotheses and constants to find what connects them.

This is a large open-source research effort. **Contributions are extremely welcome.** A single counterexample, a proof of one step or a reference we missed can change the direction of the work.

| [Explore an open question](QUESTIONS.md) | [Verify a result](VERIFY.md) |
| --- | --- |
| Try a new construction, connect two statements or explain why a hypothesis matters. | Check a calculation, find a gap in an argument or replay a proof in Lean. |
| [Try a prompt in a fresh AI chat](METHODS.md#try-it-in-a-fresh-chat) | [Get started with Lean 4](LEAN.md) |

You can join with an AI subscription, a Lean installation or just pencil and paper. [Comment on an issue](https://github.com/artuskg/serious-integers-public/issues) or [share a finding](CONTRIBUTING.md). No fork required.

## Why skip eight?

The [four-term equation](statements_only/statements_only/FourTermEquation.lean#L22-L28) allows exponent 7, skips 8 and resumes at 9. Drop that one exception and two quadrics give solutions of unbounded height **over a single number field**, even after every pairwise cancellation is excluded.

[Follow the proof](notes/why-eight.md) or [reproduce the calculations](RESULTS.md). You can also check the count of [1,029 nonplanar sextics on the Fermat septic](RESULTS.md#the-fermat-septic) and the [conditional Lean implication from two abc hypotheses to sharp Szpiro](RESULTS.md#two-abc-hypotheses-imply-sharp-szpiro).

## What has been checked?

The current counts are on [the status page](STATUS.md). It is generated from the committed research register and the whole-statement decisions, so it is the one place the totals are stated. **Gate C** allows the accepted external Lean inputs. **Gate D** allows none. Results marked **CONDITIONAL-PREPRINT** earn **0** closure credit.

[Status by statement](STATUS.md) and the [claim index](CLAIMS.md) separate the mathematical claims, their assumptions and the evidence for them. AI systems help propose and critique arguments. [How we work](METHODS.md) explains how model checks, exact computations, Lean proofs and independent reviews differ.

[Original statements](statements_only/statements_only/) · [Research index](wiki/INDEX.md) · [Detailed evidence](STRENGTH_LEDGER.md) · [Corrections](attacks/wave-20/ACTIVE_ERRATA.md)
