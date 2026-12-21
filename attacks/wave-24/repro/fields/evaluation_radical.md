# Evaluation and alternating forms over the binary field

## 1. LOAD-BEARING PROVED

These two finite algebra results have independent module closures. The underlying field in both is k = ZMod 2.

### Evaluation

For a finite abelian group G write T=G[2], D=2G and X=Hom(G,k). Restriction of evaluation gives ev from T to the dual of X. Its kernel is T∩D, whose order is 2 to the 4-rank. The orders of T, G/D and X agree. For any k-linear map j from X to T define R(j)(x,y)=y(j(x)). Its rank deficit relative to ev is the dimension of T/(im j + ker ev). Equality in the rank bound requires coverage modulo the kernel. Two maps induce the same form exactly when their pointwise difference takes values in D. If j(w)=0 then w is radical for the alternating part exactly when w kills the image of j.

See [Eval86.applied](evaluation86/R09Evaluation86Apply.lean) and its typed consumers. The application instantiates the contract at trivial and odd order, C₄ × C₂ and C₂ × C₂.

### Radical

For a binary space V of dimension d and a bilinear form R, put A=R+Rᵗ and s=rank A. For each nonzero w the functional A(−,w) descends to V modulo the span of w. Its kernel K(w) is canonically the upstairs kernel modulo that span. Its dimension is d−1 on the radical, d−2 otherwise. Write h=2^d and L=2^(d−s)−1. There are L nonzero radical marks. The radical contains a nonzero mark in odd dimension.

If the fibres C(w) are given with linear equivalences to K(w), their total size satisfies

    4 ∑ #C(w) = h(h−1+L) ≤ 2h(h−1).

Equality in this bound holds exactly for symmetric R, including the zero-dimensional boundary. See [Radical86.Applied.consume](radical86/R09Radical86Apply.lean), byRank and identityFamily.

## 2. CONDITIONAL / PARTIAL / NUMERIC

No class group, ideal realization or arithmetic parametrization is part of either module. A family of empty sets cannot supply the required equivalences. An unpointed torsor needs a choice of point or a separate cardinality argument.

### Reproduction

Use Lean 4.34.1 at 5045d0056413266e57c625dcd7c365b10e377c52 and Mathlib at d13f23b723b8a846827a245b89c10fc7d3f11612. Verify the enclosing SHA256SUMS first. For each row copy just its five sources into a distinct empty directory. Set the Lean search path to that directory followed by the compatible compiled Mathlib and dependencies. No sibling project objects are needed.

| Directory | Stem | Checked local declarations |
| --- | --- | ---: |
| evaluation86 | R09Evaluation86 | 166 |
| radical86 | R09Radical86 | 188 |

Set stem to the indicated value. Run in each clean directory, using the matching toolchain.

~~~sh
set -eu
for suffix in Freeze '' Apply Audit
do
    m="$stem$suffix"
    lean -j2 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
done
for suffix in Freeze Apply Audit
do
    leanchecker -v --fresh "$stem$suffix"
done
lean "CheckAxioms_$stem.lean"
~~~

Require the four named modules, the indicated count, three successful fresh checks and zero legacy and unexpected axioms. The only permitted axiom dependencies are propext, Classical.choice and Quot.sound. The shipped files are exact copies of the replay inputs. These counts describe those replays. No rebuild after packaging is claimed.

## 3. HUNCHES & UNEXPLORED BRIDGES

A potential arithmetic application would supply one j, match a family of marked fibres to the resulting quotient kernels and keep track of which classes are doubled. The two separate results do not supply these identifications.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

A nonzero map can be invisible under evaluation. Even distinct maps can give the same nonzero form, and full visible rank need not imply surjectivity onto T. On the binary plane a nonsymmetric cross form gives total 3 while a symmetric dot form gives 6. Thus the dimension of V alone cannot price every family.

## 5. DO-NOT-REDO AND KILL CRITERIA

Preserve the doubled subgroup in the evaluation test, the j(w)=0 guard, the nonzero mark in the quotient and the fibrewise equivalences in the sum. Reject a dimension subtraction outside its branch. Keep the two environments separate when checking declaration counts.

~~~yaml
completion_record:
  version: 2
  proved: "Evaluation deficit, quotient kernels, radical marks and exact sums with specified fibres."
  open_assumptions: "The arithmetic realization of j and the fibre equivalences are separate inputs."
  hunches: "An arithmetic realization could give exact prices for the marked family."
  refuted: "Full visible rank does not require surjectivity."
  do_not_redo: "Keep invisible maps and the zero-dimensional case in the controls."
  gate_c_delta: "0/6"
  gate_d_delta: "0/6"
  research_leverage: "Separates hidden torsion from the effect of the alternating rank."
  audit_needed: "Recheck the axiom closures if the source set or toolchain changes."
  next_attack: "Construct the arithmetic map and the marked equivalences."
~~~
