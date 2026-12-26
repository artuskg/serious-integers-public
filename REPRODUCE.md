# Reproduce three results

These examples show how to rule out a stronger claim, check a finite classification and inspect a conditional theorem. For the full [41-statement archive](statements_only/statements_only/), see [current status](STATUS.md), the [numbered results ledger](RESULTS.md) and [errata](attacks/wave-20/ACTIVE_ERRATA.md).

For the first two examples, start at the repository root on Linux with Python 3.12. Keep the virtual environment active for both.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python3 -m pip install sympy==1.14.0 mpmath==1.3.0
```

## Why eight?

The [four-term bound](statements_only/statements_only/FourTermEquation.lean#L22-L28) excludes exponent eight. With coefficients $(1,-1,1,-1)$, two quadrics produce a genus-one curve of solutions at eight. Infinitely many points over one fixed number field survive the exclusion of pairwise cancellations. Their heights are unbounded.

```sh
python3 wiki/tools/check_elliptic_quartics.py
```

Look for `j(E)=11090466/2401`. The [script](wiki/tools/check_elliptic_quartics.py) checks the polynomial identity, the determinant of the pencil of quadrics and the invariants. To check the arithmetic of the point used in the [fixed-field proof](notes/why-eight.md#why-one-number-field-suffices), run

```sh
python3 - <<'PY'
from fractions import Fraction
D, x, y = 46, 414, 8464
assert y**2 == x**3 + D**2*x - 2*D**3
m = Fraction(3*x**2 + D**2, 2*y)
print(m, m**2 - 2*x)
PY
```

The output `61/2 409/4` gives the tangent slope and the first coordinate of the double. The [argument](notes/why-eight.md) explains why that fraction implies infinite order and why the field can stay fixed. The original range of exponents remains a separate problem.

## The Fermat septic

On $x_0^7+x_1^7+x_2^7+x_3^7=0$ over $\overline{\mathbb Q}$, the [computer-assisted classification](attacks/wave-11/fable_w11_x7_nodal_sextics.md) finds **1,029 integral nonplanar curves of degree six**. All are smooth of genus four. The proof uses intersections with the surface’s 147 lines to constrain the possible curves.

```sh
python3 attacks/checks/fable_w11_x7_nodal_sextics_check.py --stage all
```

Expect `stages 7/7 passed`. In the output, `join` finds 1,029 nonplanar classes and `curves` matches them to 1,029 curves of self-intersection $-12$. Two distinct integral curves have nonnegative intersection, so they cannot share one of these classes. The [checker](attacks/checks/fable_w11_x7_nodal_sextics_check.py) handles the finite search. The proof explains why every eligible curve enters it.

**A correction worth checking.** Plane and quadric sections give enough relations among the lines over the rationals. Over the integers their subgroup has index $7^4$ in the full lattice of relations. This index concerns relations among the lines, a different question from whether the lines generate the numerical divisor group.

```sh
python3 - <<'PY'
from attacks.checks.astra_audit_fable_x7_d6_check import lattice
r = lattice()
print(r["relation_index"], r["relation_rank_mod7"], r["full_kernel_rank_mod7"])
PY
```

The output `2401 52 56` gives the index and the two ranks after reducing the relation lattices modulo seven. The [second calculation](attacks/wave-11/astra_audit_fable_x7_d6_classification.md#1-the-two-lattice-indices) explains why the quotient is $(\mathbb Z/7)^4$. The [code](attacks/checks/astra_audit_fable_x7_d6_check.py#L173-L214) also produces a [missing relation and a functional that detects it](VERIFY.md#one-missing-relation). Can you [explain the four classes by symmetry](QUESTIONS.md#one-orbit-for-four-relations)?

## Two abc hypotheses imply sharp Szpiro

**This is a conditional Lean theorem.** The [number-field abc statement](statements_only/statements_only/AbcInequalityFields.lean) and [rational abc statement](statements_only/statements_only/AbcInequalityRationals.lean) are both inputs. The conclusion is the archive’s [sharp Szpiro statement](statements_only/statements_only/SzpiroConjectureSharp.lean).

After [setting up Lean](LEAN.md), run the following command from the repository root.

```sh
python3 tools/replay_public_lean.py --target szpiro
```

The replay tests the [theorem with both premises](attacks/lean_direct/DirectArrow_E09Joint_Complete.lean#L1268-L1277). Look for this type in the output of the same command with `--dry-run` added.

```lean
AbcInequalityFields.Statement → AbcInequalityRationals.Statement →
    SzpiroConjectureSharp.Statement
```

A dry run prints the generated file without running Lean. Compare the actual replay with the [recorded audit](attacks/wave-10/gateb_lean_audit_w10_e09joint_carbon.md). For `abc_fields_and_rationals_implies_szpiroSharp`, expect only `propext`, `Classical.choice` and `Quot.sound`. A dependency on `sorryAx` would invalidate this check. The two abc premises remain visible in the type even when the axiom check passes.

[Report a discrepancy](CONTRIBUTING.md) · [Verify another result](VERIFY.md) · [Try a new approach](QUESTIONS.md)
