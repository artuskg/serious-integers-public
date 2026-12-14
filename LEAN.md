# Replay a proof in Lean 4

**Two abc hypotheses imply sharp Szpiro.** The proof takes both number-field abc and rational abc as inputs. Lean checks the implication. Neither input is proved here.

[Read the final step](attacks/lean_direct/DirectArrow_E09Joint_Complete.lean#L1261-L1277) · [See the exact conclusion](statements_only/statements_only/SzpiroConjectureSharp.lean#L237-L252) · [Inspect the script](tools/replay_public_lean.py)

## Run it

From the repository root, use Python 3.9 or newer, Git and [elan](https://lean-lang.org/install/) with `lean` and `lake` on your path. The first run needs network access and several gigabytes for Lean, Mathlib and its precompiled dependencies. Allow elan to install the pinned toolchain if prompted.

```sh
python3 tools/replay_public_lean.py
```

**Just want to inspect the inputs?** Run `python3 tools/replay_public_lean.py --dry-run` with Python alone. This checks the statement hashes and prints the source list and the generated Lean file. It runs no Lean commands.

| To check | Add to the command | Source |
| --- | --- | --- |
| [Field abc](statements_only/statements_only/AbcInequalityFields.lean) and [rational abc](statements_only/statements_only/AbcInequalityRationals.lean) → sharp Szpiro | `--target szpiro` | [Joint implication](attacks/lean_direct/DirectArrow_E09Joint_Complete.lean#L1269-L1273) |
| Sharp uniform Mordell → ordinary uniform Mordell, plus sharp Szpiro → ordinary Szpiro in the same file | `--target mordell` | [Both implications](attacks/lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L240-L250) |

The default runs both rows. A clean Mathlib checkout at the pinned revision can be reused with `--mathlib /path/to/mathlib4`. Otherwise the script keeps a shallow clone under `$XDG_CACHE_HOME/serious-integers` or, if that variable is unset, in `.cache/serious-integers` under your home directory. It runs `lake exe cache get` if the Mathlib object is missing.

## Read the result

Look for the final **PASS** and the axiom lines for the selected theorems. A nonzero exit means verification did not finish successfully. A download or setup failure leaves the proof unchecked.

1. The script checks the SHA-256 hashes of the original statement files. It prints the hashes of the proof files too, so you can identify any local edits.
2. Lean compiles the selected sources in a fresh temporary directory. The script puts that directory first on Lake’s resolved search path and checks both the compiler’s dependency paths and the module lookup used by `leanchecker`. Each archived file deliberately includes `theorem statement : Statement := sorry`. Expect these warnings. The uppercase `Statement` names the proposition. The lowercase `statement` is an admitted proof.
3. A new Lean file imports the proofs, applies each theorem at its advertised type and checks its defining module, exact premises and conclusion. It prints `#print axioms`. The script rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. As a control, the same axiom collector must find `sorryAx` on every imported archive placeholder.
4. In addition to compilation, `leanchecker -v` replays each local proof module and the new file against their imports. It uses Lean’s own kernel. Mathlib and the toolchain are trusted inputs. The axiom check covers the named implications and their new uses. A full audit of every declaration or a review of the mathematical definitions is separate work.

The [abc audit](attacks/wave-10/gateb_lean_audit_w10_e09joint_carbon.md?plain=1#L5-L11) and [uniform Mordell audit](attacks/wave-04L/gateb_lean_audit_w4Lb_astra.md?plain=1#L38-L49) give the historical evidence. This script uses [Lean 4.34.1](https://github.com/leanprover/lean4/commit/5045d0056413266e57c625dcd7c365b10e377c52) and [Mathlib 4.34.1](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612).

## Contribute one check

Read [the sharp uniform Mordell statement](statements_only/statements_only/UniformMordellCountSharp.lean#L105-L116). Its two conjuncts are `Count` and `Model`. Can you give a standalone proof of the [ordinary count](statements_only/statements_only/UniformMordellCount.lean#L68-L71) using only `Count`? Look at [where the existing proof uses its premise](attacks/lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L244-L250). Keep the archive unchanged and include `#print axioms` for your new theorem. The replay command checks only the listed theorems.

[Share a result or a failed replay](https://github.com/artuskg/serious-integers-public/issues/new). Include `git rev-parse HEAD`, any local edits, the command, the two revisions printed at startup and the axiom lines or first error. A [source review](VERIFY.md) is useful even without a Lean installation.
