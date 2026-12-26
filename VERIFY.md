# Verify one result

A short review can settle a real question. Pick one calculation, try it before reading the proposed proof, then report what you checked and what remains uncertain. You can paste a problem into a [fresh AI chat](METHODS.md#try-it-in-a-fresh-chat), work it out on paper or run a compiler.

| Try this | What could go wrong? |
| --- | --- |
| [Quadratic Roth](#quadratic-roth) · worked example | A proof might silently assume a reduced fraction. |
| [One missing relation](#one-missing-relation) · modular arithmetic | Relations can span over the rationals and still miss integral vectors. |
| [Zeta near the centre](#zeta-near-the-centre) · analysis | A numerical plot can miss a zero. |
| [Uniform Mordell in Lean](#uniform-mordell-in-lean) · compiler | An implication might depend on an extra assumption or a placeholder. |
| [The height bound in equation (15)](#the-height-bound-in-equation-15) · inequalities | A discarded place or a strict inequality could change the cutoff. |

## Quadratic Roth

Does the [printed bound](https://github.com/artuskg/serious-integers-public/blob/0d040ddadd9d25c065fcf434b250a1dc204038f1/statements_only/statements_only/EffectiveRoth.lean#L12-L20) work with the original denominator, even at equality in the height test?

```text
Let f(T)=aT^2+bT+c have integer coefficients, a != 0, and be irreducible
over Q with a real root alpha. Let C=|a|+|b|+|c| and u=n+1 for n>=0
an integer. Let x,y be integers with y>0. All unmarked logs are natural.
Set M=2^(2^64 * u^6 * (floor(log2(2*u))+2)^5).

Prove or refute that log y >= M*(1+log C) implies
             |alpha-x/y| > y^(-2-1/u).
Keep x=0, unreduced fractions and the strict conclusion in scope.
Find a smaller sufficient threshold if possible.
```

<details>
<summary>Worked review · a short proof with the original denominator</summary>

Write $q=x/y$. Since $f$ has no rational root, $y^2 f(q)$ is a nonzero integer. Thus $|f(q)|\ge y^{-2}$ for every allowed numerator and denominator.

We have $|a\alpha|\le C$. For $|\alpha|\le1$ use $|a|\le C$. Otherwise divide $a\alpha^2=-b\alpha-c$ by $\alpha$. If $\delta=|q-\alpha|\le y^{-2-1/u}\le1$, then

$$
 y^{-2}\le |f(q)|=\delta\,|2a\alpha+b+a(q-\alpha)|\le3C\delta.
$$

Consequently $\log y\le u\log(3C)$. Even the smaller threshold $\log y\ge2u(1+\log C)$ contradicts this because $C\ge1$ and $\log 3<2$. The printed multiplier satisfies $M\ge 2^{2u}>2u$.

**Scope.** This proves the strict inequality on paper for quadratics. It leaves degrees three and higher open and gives no Lean certificate.

</details>

[Compare the original derivation](https://github.com/artuskg/serious-integers-public/blob/0d040ddadd9d25c065fcf434b250a1dc204038f1/attacks/wave-20/astra63_w20_effective_subspace_r2_formula15_and_4file_chain.md?plain=1#L235-L240) · [Report a check or improvement](https://github.com/artuskg/serious-integers-public/issues/new?title=%5BCheck%5D%20Quadratic%20Roth%20bound&body=https%3A%2F%2Fgithub.com%2Fartuskg%2Fserious-integers-public%2Fblob%2Fmain%2FVERIFY.md%23quadratic-roth%0A%0AStep%20checked%0A%0AArgument%20or%20reproduction%0A%0AWhat%20remains%20unchecked%0A)

## One missing relation

The [Fermat septic computation](REPRODUCE.md#the-fermat-septic) uses 147 lines. Here is a small candidate witness you can check by hand. No intersection matrix is needed for this version.

```text
Use three 7-by-7 grids of formal basis vectors L(i,a,b), i=0,1,2,
a,b=0,...,6. A set denotes the sum of its vectors. A plane P is one
row or column of any grid. Let H be row a=0 in grid 0. For t modulo 7,
a quadric Q is one of the following pairs of diagonals, added together.

grid 1, a+b=t  and  grid 2, a+b=t
grid 0, a+b=t  and  grid 2, a-b=t
grid 0, a-b=t  and  grid 1, a-b=t

Let R be the integral span of all P-H and Q-2H. Put
w = 6H - sum L(i,a,b) over i=1,2 and a+b>=7 (ordinary integer sum).
Is 7w in R but w outside R? Exhibit an integral combination for 7w.
Try summing the coefficients of row a=0 minus those of row a=1
in grid 1, modulo 7. Test it on every generator type and on w.
```

**Check both directions.** The identity for $7w$ puts $w$ in the rational span. A functional killing $R$ and taking a nonzero value on $w$ then proves that integral generation fails. This detects one missing class. For the other three, [try the symmetry question](QUESTIONS.md#one-orbit-for-four-relations).

**Prefer code?** Reconstruct the intersection matrix $G$ from the [line equations](https://github.com/artuskg/serious-integers-public/blob/0d040ddadd9d25c065fcf434b250a1dc204038f1/attacks/wave-11/fable_w11_x7_nodal_sextics.md?plain=1#L32-L45) and verify $Gw=0$ over the integers. Compare the [other witness](https://github.com/artuskg/serious-integers-public/blob/0d040ddadd9d25c065fcf434b250a1dc204038f1/attacks/wave-11/astra_audit_fable_x7_d6_classification.md?plain=1#L13-L21) and [exact index calculation](https://github.com/artuskg/serious-integers-public/blob/0d040ddadd9d25c065fcf434b250a1dc204038f1/attacks/checks/astra_audit_fable_x7_d6_check.py#L173-L214). The full index $7^4$ needs more than one nonzero pairing.

[Report a relation check](https://github.com/artuskg/serious-integers-public/issues/new?title=%5BCheck%5D%20Integral%20relations%20among%20the%20147%20lines&body=https%3A%2F%2Fgithub.com%2Fartuskg%2Fserious-integers-public%2Fblob%2Fmain%2FVERIFY.md%23one-missing-relation%0A%0AStep%20checked%0A%0AArgument%20or%20reproduction%0A%0AWhat%20remains%20unchecked%0A)

## Zeta near the centre

How much can you prove about the two ordinary Artin quotients by controlling their common denominator alone?

```text
Let s=1/2+it with |t|<=21/20000. Prove |zeta(s)|>3/25 without a
zero table or floating-point assumptions. Start from the alternating
Dirichlet series eta(s)=(1-2^(1-s))*zeta(s). Pair consecutive terms,
write eta(s)/s as an integral, and bound the loss from the cosine.
Give an exact comparison at the endpoint.

For number fields F and K, assume the Dedekind zeta functions zeta_F and
zeta_K are holomorphic away from 1. What follows about poles and zeros
of zeta_F(s)/zeta(s) and zeta_K(s)*zeta_F(s)^2/zeta(s)^3 here?
```

**Check the tail.** Taking only the first pair at $t=0$ gives a lower bound. For $t\ne0$ the cosine can change sign arbitrarily far out. Account for that tail and say which numerator questions remain open. The [application to an $A_5$ extension of $\mathbb Q$](https://github.com/artuskg/serious-integers-public/blob/0d040ddadd9d25c065fcf434b250a1dc204038f1/attacks/wave-21/astra63_w21_step1_flagships_d01_d12_hostile_triage.md?plain=1#L67-L88) uses fields of degrees five and thirty.

[Report an analytic check](https://github.com/artuskg/serious-integers-public/issues/new?title=%5BCheck%5D%20The%20central%20zeta%20estimate&body=https%3A%2F%2Fgithub.com%2Fartuskg%2Fserious-integers-public%2Fblob%2Fmain%2FVERIFY.md%23zeta-near-the-centre%0A%0AStep%20checked%0A%0AArgument%20or%20reproduction%0A%0AWhat%20remains%20unchecked%0A)

## Uniform Mordell in Lean

Does the argument use the sharp model bound, or does the count alone suffice? The sharp statement is a conjunction. The proof takes an implication as its goal and leaves the sharp statement as a hypothesis.

Follow the [Lean setup](LEAN.md), then run this from the repository root.

```sh
python3 tools/replay_public_lean.py --target mordell
```

The target includes the Szpiro implication from the same file. For this review, inspect the type and axiom report for the following declaration.

```lean
import DirectArrow_Szpiro_UnifMordell

example : UniformMordellCountSharp.Statement → UniformMordellCount.Statement :=
  uniformMordellSharp_implies_uniformMordell

#print axioms uniformMordellSharp_implies_uniformMordell
```

**What to send.** Give the revision, Lean and Mathlib versions, command and actual axiom list, or the first build error. A successful check permits only `propext`, `Classical.choice` and `Quot.sound`. Flag any dependency on `sorryAx`. Keep the archive statements unchanged.

**Without a compiler**, compare the [sharp type](https://github.com/artuskg/serious-integers-public/blob/0d040ddadd9d25c065fcf434b250a1dc204038f1/statements_only/statements_only/UniformMordellCountSharp.lean#L65-L116), [ordinary type](https://github.com/artuskg/serious-integers-public/blob/0d040ddadd9d25c065fcf434b250a1dc204038f1/statements_only/statements_only/UniformMordellCount.lean#L37-L73) and [proof](https://github.com/artuskg/serious-integers-public/blob/0d040ddadd9d25c065fcf434b250a1dc204038f1/attacks/lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L195-L250). Trace the curve conversion, genus, point count and degree bound. Label this a source review.

**Extra challenge.** In a separate Lean file prove `UniformMordellCountSharp.Count → UniformMordellCount.Statement`. Report the axioms of the new declaration too. This stronger implication is outside the replay command above.

[Report a Lean or source check](https://github.com/artuskg/serious-integers-public/issues/new?title=%5BCheck%5D%20Uniform%20Mordell%20implication&body=https%3A%2F%2Fgithub.com%2Fartuskg%2Fserious-integers-public%2Fblob%2Fmain%2FVERIFY.md%23uniform-mordell-in-lean%0A%0ARevision%20and%20toolchain%0A%0ACommand%20and%20axiom%20report%20or%20first%20error%0A%0AWhat%20remains%20unchecked%0A)

## The height bound in equation (15)

A descent argument replaces a point of height $h$ by one of height $h_z$. Can we recover the stated bound for $h$ if the original product test holds with equality?

```text
Take s>=1, D>0, gamma>0, D <= D' <= D*(1+gamma/4),
q=s*D', tau=D*gamma/4 and E>=1. Take h,h_z,b1,b2,C>=0.
Suppose real numbers d_v have finite support, sum d_v=h_z-h,
and d_v<=B_v with B_v>=0 and sum B_v<=b2*E. For a subset S assume

s*D*(1+gamma)*h <= P - s*D*sum_{v in S} d_v + s*D*b1*E,
P <= (q+tau)*h_z + C*E.

Derive h <= E * (C+s*D*(b1+b2)+(q+tau-s*D)*b2)
                  / (s*D*(1+gamma)-q-tau),
or show the first invalid inference. Check the denominator is at least
s*D*gamma/2. Can you handle omitted indices without a factor |S|?
Keep every weak inequality and test s=1 at the extreme allowed D'.
```

**Check the signs.** Use $d_v$ for the weighted log of $\|z\|_v/\|x\|_v$. Track the complement of $S$ and justify the sign of $q+\tau-sD$ before replacing $h_z$ by an upper bound. Compare [the local argument and equation (15)](https://github.com/artuskg/serious-integers-public/blob/0d040ddadd9d25c065fcf434b250a1dc204038f1/attacks/wave-20/astra63_w20_effective_subspace_row18_allrank_descent.md?plain=1#L210-L251). This tests one step. The [comparison with the prescribed cutoff](https://github.com/artuskg/serious-integers-public/blob/0d040ddadd9d25c065fcf434b250a1dc204038f1/attacks/wave-20/astra63_w20_effective_subspace_row18_allrank_descent.md?plain=1#L260-L294) remains a separate problem.

[Report a check of equation (15)](https://github.com/artuskg/serious-integers-public/issues/new?title=%5BCheck%5D%20Equation%20%2815%29%20in%20subspace%20descent&body=https%3A%2F%2Fgithub.com%2Fartuskg%2Fserious-integers-public%2Fblob%2Fmain%2FVERIFY.md%23the-height-bound-in-equation-15%0A%0AStep%20checked%0A%0AArgument%20or%20reproduction%0A%0AWhat%20remains%20unchecked%0A)

## How to reply

[Look for an existing discussion](https://github.com/artuskg/serious-integers-public/issues?q=is%3Aissue). Add a comment there or use the links above to open an editable issue draft. Nothing is posted until you submit it.

Give the exact step, what you found, how to check it and what you left unchecked. If you used AI, say what it did and what you checked yourself. A reference, a counterexample or the first failed step can stand alone. [Browse more claims](CLAIMS.md) · [Contribution guide](CONTRIBUTING.md) · [Try a new approach](QUESTIONS.md)
