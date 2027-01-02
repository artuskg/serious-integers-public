# Logarithmic energy of distinct complex points

## Scope

`frozenCore` proves `Frozen.Statement` in cleanroom mode. The source is
an internal research report at repository revision
`c3c92511daa3be7e2aeb89cc0b7ee64d8822569e`, §3, lines 57–83.
The hypotheses and ordered sum are in `Frozen.lean` lines 25–58.
Write \(V(w)=\int\log|w-t|\,d\mu(t)\), \(I=\int V\,d\mu\), and
\(D=\int\log A\,d\mu\). For every admissible measure and density, every
\(q\ge1\) and every injective list of \(q\) complex points, the result is
\[
\sum_{i\ne j}\log|y_i-y_j|
\le 2q\sum_i V(y_i)-q^2 I+12q(1+\log(2q)+D).
\]
For \(\mu\)-almost every \(w\), the same \(A(w)\ge1\) bounds the mass
of every open ball \(B(w,r)\) by \(\min(1,A(w)r)\) for all \(r>0\).
No uniform upper bound on \(A\) or separation from the support is assumed.

## Proof

The proof in `Proof.lean` follows the disk count with a change of scale.

1. **Disk overlap, lines 3–126.** Normalize area by \(\pi\). The integral
   of a product of two unit-disk indicators depends only on the distance
   \(s\) of their centres, by translation and an orthogonal reflection.
   Write this integral as \(K(s)\). It lies in \([0,1]\), vanishes for
   \(s\ge2\), and is at least \((1-s)^2\) for \(s\le1\) by disk inclusion.
2. **Logarithmic scale, lines 127–280.** Put \(b=\log(2q)\) and magnify
   coordinates by \(e^{2(t+b)}\). Subtract \(\mathbf1_{t\le0}\) from the
   overlap. With \(P(t)=K(e^{2t})-\mathbf1_{t\le0}\) and \(C=\int P\),
   the bound \(|P(t)|\le2e^t\mathbf1_{t\le0}+\mathbf1_{0<t\le1}\)
   gives \(C\ge-3\). For \(x\ne w\), the centred overlap has integral
   \(C-b-\tfrac12\log|x-w|\) and absolute integral at most
   \(3+\left|b+\tfrac12\log|x-w|\right|\). The step difference is a signed
   difference of finite intervals, so the two infinite tails are never
   integrated separately as constants.
3. **Fubini and diagonals, lines 281–459.** For a kernel \(f\), let
   \(S(f)\) be the ordered off-diagonal sum minus \(2q\) times the mixed
   sum of integrals plus \(q^2\) times the product integral. The constant
   kernel has \(S(1)=-q\). Atomlessness removes the mixed and product
   diagonals. For the product log integral, if \(|w|\le R\) on the compact
   support, then for distinct support points \(x,w\) one has
   \(\left|\log|x-w|\right|\le4R-\log|x-w|\). Continuity bounds \(V\)
   on this compact set. This proves absolute
   integrability for the change of order. Denoting the centred kernel by
   \(F_t\), the identity is
   \[
     \int S(F_t)\,dt=-\tfrac12 S(\log|x-w|)-q(C-b).
   \]
4. **Local loss, lines 460–716.** At each centre let \(j\) count the
   points in the disk of original radius \(e^{-2(t+b)}\) and let \(m\)
   be \(q\) times its measure. The
   uncentred integrand is \((j-m)^2-j\). For \(t\le0\) the subtraction
   of the step restores the integrated diagonal \(q\). For \(t>0\), let
   \(L\) be a measurable representative of \(\log A\), and let \(v\)
   be \(q\) times the disk mass where \(L\ge t\). If there is a point
   in the disk with \(L<t\) satisfying the density estimate, the disk
   lies in the ball about it with twice the original radius. Thus
   \(m\le 2qe^te^{-2(t+b)}\le e^{-t}\). Otherwise almost all its mass has \(L\ge t\),
   so \(m=v\). In either case \(m\le e^{-t}+v\). For \(j=0\) or \(j\ge1\),
   \[
     (j-m)^2-j\ge-2e^{-t}j-2v.
   \]
   The second term charges each high-density point once after integrating
   over disk centres.
5. **Conclusion, lines 717–763.** The integral of
   \(\mathbf1_{0<t\le L(w)}\) over \(t\) equals \(L(w)\) almost everywhere.
   Hence \(\int S(F_t)\,dt\ge-2q(1+D)\). The preceding identity and
   \(C\ge-3\) give \(S(\log|x-w|)\le q(10+2b+4D)\), which fits the
   claimed constant since \(b,D\ge0\).

## Consumer and controls

The first use in §4 of the same source is the pole-set estimate at
lines 118–121. Lines 27–39, 87–100 and 102–116 give the size condition,
normalizations and measure inputs. With \(q=m\), \(d\ge8(m+1)\),
\(H,S\ge0\), \(T=1+\log d+(H+S)/d\), the adapter in `Frozen.lean`
lines 60–95 substitutes \(\sum_i V(\rho_i)=J/d\), \(I=H/d+J/d^2\),
\(D\le100T\) and the ordered-sum identity for \(D_g\). It yields
\[
D_g\le(2m/d-(m/d)^2)J-m^2H/d+2000mT.
\]
Those inputs, including construction of the pencil measure and its
hypotheses, remain premises of the application. The result node covers
the standalone energy bound. It has no remaining mathematical supplier.
The cross resultant and subsequent discriminant estimates are outside it.

The three compiled controls use normalized arclength on the unit circle
and \(A=1\) (`Frozen.lean` lines 97–244).

- The list \((0,2)\) satisfies all hypotheses and has a positive off-diagonal logarithm.
- The list \((0,0)\) fails injectivity and hence the hypotheses.
- At \(q=1\), the point \(1\) lies on the support. The ordered sum is empty and the bound holds.

## Replay evidence

The locked interface and consumer are byte-identical to the Gate 1 input.
The build used Lean 4.34.1 (`5045d0056413266e57c625dcd7c365b10e377c52`)
and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The 90 cached
artifacts for the 18 direct Mathlib imports matched the build records.
`Proof.lean` imports only `Frozen`.

The unmodified checker ran with `--lock` and `--local-safe` under the
8000 MB process-tree cap. `REPLAY.log` records fresh kernel replays of
both modules, the stored-type and dependency audit, and rejection of the
negative control. The reported axioms are `propext`, `Classical.choice`
and `Quot.sound`. The transcript parser returned the Gate 1 lock for the
two submitted files. Independent post-proof specification review remains
separate from this replay.
