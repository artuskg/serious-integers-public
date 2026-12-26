# Contributing to Serious Integers

Pick [an open question](QUESTIONS.md) or [one step to verify](VERIFY.md). A mathematical contribution can fit in a single [issue comment](https://github.com/artuskg/serious-integers-public/issues). If there’s no matching discussion, [open an issue](https://github.com/artuskg/serious-integers-public/issues/new). A pull request is welcome when you have code or text to change.

## What makes a useful reply?

Link the exact definition, line or equation. Say what you found, how someone else can check it and what remains open. For instance, here’s a short review of the [fixed-field argument](notes/why-eight.md#why-one-number-field-suffices).

> I checked the doubling step on the elliptic curve over $\mathbb Q$. At $(414,8464)$ the tangent has slope $61/2$, so the double has first coordinate $(61/2)^2-2\cdot414=409/4$. Nagell–Lutz rules out torsion. I haven’t checked the map from the intersection of the quadrics.

A precise question about an unresolved step helps too. If a proof uses a stronger hypothesis than the [original statement](statements_only/statements_only/), show where it enters. If you found an earlier result, give the theorem number and compare its assumptions.

## What to include

- **New ideas.** Describe the first lemma or experiment that could settle whether the approach works. A failed approach can be worth sharing if you can show exactly why it fails.
- **Computations.** Give the revision, command, versions and result. For a failed run, include the first error and what you expected. See the [worked examples](REPRODUCE.md).
- **Lean.** Keep the original statement files unchanged. Include the target type, build command and axiom report. The [Lean guide](LEAN.md) explains how to check for dependencies on placeholders.
- **AI assistance.** Say what the model did and what you checked yourself. Include the relevant calculation or argument. You can leave out the chat transcript. [Try a worked prompt](METHODS.md#try-it-in-a-fresh-chat).

## Joining a longer project

Check the [current status](STATUS.md) and [corrections](attacks/wave-20/ACTIVE_ERRATA.md) before relying on an older note. Several research files are regenerated periodically. For a substantial change, an issue first can help coordinate where the edit belongs and avoid duplicate work.

Issues and pull requests are public. Share only material you’re ready to publish. If you’d like credit under a particular name or handle, tell us which one. Mention the people whose work you used and link their original contributions.
