# Why the four-term bound skips eight

The [original statement](../statements_only/statements_only/FourTermEquation.lean#L14-L35) asks for a height bound on solutions of $\sum_{i=0}^3 c_i x_i^N=0$ when $N\ge 7$, $N\ne8$ and no two terms cancel. For a fixed number field and fixed nonzero coefficients, the proposed upper bound on $N$ times the projective height is a constant.

What would go wrong if we dropped just the exception at eight? We’ll find a curve of solutions, exhibit one point of infinite order and show why only finitely many multiples have to be discarded.

## Two quadrics explain the exception

Take $\lambda^4=2$ and impose the following equations in projective three-space.

$$
x_0^2+x_2^2=-\lambda x_1 x_3,\qquad
x_1^2+x_3^2=-\lambda x_0 x_2.
$$

Set $p=x_0x_2$ and $s=x_1x_3$. Substitution into $a^8+b^8=(a^2+b^2)^4-4a^2b^2(a^2+b^2)^2+2a^4b^4$ gives

$$
x_0^8+x_2^8-x_1^8-x_3^8=(\lambda^4-2)(s^4-p^4)=0.
$$

The pencil of quadrics has determinant $(u^2-\lambda^2v^2/4)(v^2-\lambda^2u^2/4)$ with four distinct roots. The intersection $E$ is smooth. Indeed, a singular point would lie in the kernel of a pencil member. Its adjugate would be zero or proportional to the outer product of that point with itself. Both determinant derivatives would vanish because the point lies on both quadrics. This contradicts simplicity. A smooth complete intersection of two quadrics in $\mathbb P^3$ is connected by the Koszul resolution and has genus one by adjunction.

### Where this curve fits in the classification

Over an algebraic closure, our curve is one of the 384 exceptional octics listed in [Sutherland’s statement of the low-genus classification](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/further/statements/LowGenusFermatCurves.lean#L37-L72). To check the match directly, choose $\eta^8=-1$. Multiplying the second and fourth coordinates by $\eta$ puts the equation on the all-plus Fermat surface. After `pairSwap 1` the coordinates are $(x_0,x_2,\eta x_1,\eta x_3)$. Take

$$
\beta=-\lambda/\eta^2,\qquad \gamma=-\lambda\eta^2,\qquad \delta=\beta^2.
$$

Then $\delta^2=-2$, $\gamma^2=-\delta$ and $\beta^8=\gamma^8=4$. Dividing the two equations in `IsOnQuadricPair` by $\delta$ and $\delta\eta^2$, respectively, gives exactly our two quadrics. This checks membership in the displayed family. Our construction below also exhibits infinitely many points over one fixed field.

The [separate octic equal-sums statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/further/statements/OcticEqualSums.lean#L18-L21) requires some prime above 2 with ramification index one. In any number field containing $\lambda$, each normalized integer valuation above 2 satisfies $v(2)=4v(\lambda)$. Every such index is divisible by four.

## Why one number field suffices

We need infinitely many points **over one fixed field**. Allowing the field to grow with the point would change the proposed bound. Here is the [explicit construction](../attacks/wave-17/astra_w17_41file_root_dag_bmy_and_tower_forensics.md#an-infinite-off-lines-family-at-eight).

On $x_1=1$ put $t=x_3$ and $w=(x_0^2-x_2^2)/(i\lambda)$. Then $w^2=2t^4+3t^2+2$. Setting $X=2t^2$ and $Y=2tw$ gives $Y^2=X(X^2+3X+4)$. This nonconstant map extends over the smooth projective curve.

Choose $D=46$, $A^2=-\lambda+i\lambda\sqrt D/2$ and $B^2=i/\lambda$. Work throughout over $F=\mathbb Q(\lambda,i,\sqrt D,A,B)$. On $E$ the points

$$
P=(A:1:-5/(\lambda A):2),\qquad O=(B:1:iB:0)
$$

map to $(8,4\sqrt D)$ and $(0,0)$ respectively. To check the first point, use $A^2(-\lambda-i\lambda\sqrt D/2)=25/\lambda^2$. The change $x=D(X+1)$, $y=D\sqrt D\,Y$ gives the elliptic curve over $\mathbb Q$

$$
y^2=x^3+D^2x-2D^3.
$$

Now $P$ maps to $Q=(414,8464)$. The tangent slope $61/2$ gives $x(2Q)=(61/2)^2-2\cdot414=409/4$. Nagell–Lutz gives integral coordinates for every finite rational torsion point on this nonsingular integral model. Thus $2Q$ and hence $Q$ have infinite order.

There is a small catch. The image of $O$ is the point $T=(D,0)$ of order two. Taking $O$ as origin on $E$, we must translate the map by $-T$ to obtain a group homomorphism. Since $Q-T$ still has infinite order, so does $P$ over $F$.

For $c=(1,-1,1,-1)$ each pairwise cancellation condition cuts out a union of planes over an algebraic closure. The complete intersection is irreducible and lies in no plane, so it meets each such union in finitely many points. Infinitely many multiples of $P$ remain. Northcott’s theorem makes their projective heights unbounded. **The proposed extension to eight is false.** This leaves the original range of exponents open.

## The meromorphic question

Over $\mathbb C$ pull back by a uniformization $\mathbb C\to E(\mathbb C)$. For $\eta^8=-1$ set

$$
 f=x_0/x_3,\qquad g=x_2/x_3,\qquad h=\eta x_1/x_3 .
$$

Then $f^8+g^8+h^8=1$. At $x_3=0$ set $x_0=1$. We get $x_2=\pm i$ and $x_1^2=-\lambda x_2$, giving four distinct points with all three numerators nonzero. They account for the full degree of a hyperplane section. Hence each function has four simple poles per lattice cell. All three are nonconstant elliptic functions, transcendental as meromorphic functions on the plane. No pair of powered terms cancels identically.

This triple appears to contradict two nonexistence claims for **meromorphic** functions. Compare [Ng and Yeung, v2, Theorem 1.2 and §6](https://arxiv.org/pdf/1612.01290v2) and [Li, Yi and Korhonen, v6, Theorem 8 and Corollary 1](https://arxiv.org/pdf/2411.01509v6). This example has poles and says nothing about the corresponding entire-function claim at six.

One concrete test is the derivative estimate used on page 12 of the first preprint. For the above functions,

$$
\frac{T(r,f')}{T(r,f)}\longrightarrow 2,\qquad
\frac{T(r,g'')}{T(r,g)}\longrightarrow 3.
$$

Indeed, if a meromorphic elliptic function has degree $d$ on a torus with period cell area $V$, its Nevanlinna characteristic has leading term $\pi d r^2/(2V)$. To see this, choose a generic origin. For each value $a$ on the unit circle, a cell contains $d$ preimages counted with multiplicity. Boundary cells contribute $O(r)$, uniformly in $a$, to the disk count. Integrate the count against $dr/r$ and average over the unit circle in $a$. Jensen’s formula and the identity $\operatorname{avg}_{|a|=1}\log|z-a|=\log^+|z|$ give the characteristic up to a constant.

The common pole divisor of $f,g,h$ has degree four on the torus. The same cell count gives its integrated counting function the full leading term of each characteristic. Thus each proximity function is lower order. For $[f:g:h:1]$ the poles count only once and the proximity is bounded by the sum of the three proximities up to a constant. So the projective characteristic has the same leading term as $T(r,f)$.

Differentiating the four simple poles once and twice gives degrees eight and twelve. In units of that common leading term, the sum of $T(r,f),T(r,g),T(r,f'),T(r,g'')$ contributes $1+1+2+3=7$. The displayed upper bound of $4+\varepsilon$ on page 12 fails for small $\varepsilon$. This calculation concerns only the first preprint.

**Review request.** Check the hypotheses against those exact versions. Where does the proof of Theorem 8 in the second paper exclude this example? Is there a flaw in the construction? Please [share a page number and a local calculation](../QUESTIONS.md#what-happens-at-eight), or a reference to an earlier resolution. We make no priority claim here.

## What the computer checks

The [reproduction instructions](../REPRODUCE.md#why-eight) cover the polynomial identity, pencil, invariants and doubling calculation. The fixed-field and meromorphic arguments still require the mathematical steps given here. A second [construction over a quadratic field](../attacks/wave-06/webui_audit_w6_05_07_carbon.md?plain=1#L66-L88) uses different coefficients.
