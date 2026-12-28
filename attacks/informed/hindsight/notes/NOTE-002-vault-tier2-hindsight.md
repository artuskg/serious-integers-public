# Two second-digit systems with empty base locus at a unit stage

**FAST-AUDIT · GB23-O2 and GB23-O3 · [HYP] [unchecked].** I get the construction exit of both questions, for sufficiently large **fixed** arrays. A rank-three extension works in both cases. On a fixed surface in (S) over $\mathbf Q$ the arithmetic application below uses U alone. Its $p$-curvature rules out small quotients on curves. A determinant then kills the global obstruction to lifting, including over the entire Frobenius thickening. In the elliptic example the positive bundle is on the product with the pencil of moving lines. The elliptic cotangent alone would give nothing.

Here are the claims over $\overline{\mathbf F}_p$, with arbitrary second digits of the two defining forms in (S). Fix the characteristic-zero data first and take good reductions at sufficiently large primes. Write $x_i,y_i$ for digits zero and one, of raw weights $1/p,1$. The stage is one coordinate $x_u$ at length two.

* **(S)** Take any fixed smooth complete intersection of two forms $f_1,f_2$ of degrees $d_1,d_2$ in $\mathbf P^4$ with ample cotangent, and append $\sum A_i X_i=1$. All weights are $1/4$. Any coordinate can be the stage. This class is nonempty by the ample complete intersection theorem of Brotbek–Darondeau and openness, taking a closed point of the parameter space.
* **(E)** Take $F=X^3-Y^2 Z-2Z^3=0$, $AZ+BY=1$, stage $Z$. Cone weights are $1/4$. Both Bézout weights can be the same **positive** constant $\epsilon\le1/224$ chosen below.

In each case there are fixed integers $g,k$ and $\gamma=g/4-1/8$ such that for **every** $p>k$ the common zeros of the first-stage members on the Witt solutions are **exactly** $x_u=0$. This includes every lift over that open, also $X_0=0$ in (E) when $Z_0\ne0$. The proof gives existence and a linear system to build the members. I have no practical numerical $k$ and make no claim for $k=238$.

**Where this comes from.** [EXTERNAL-HYP] [unchecked] Dexter's one-variable horizontal Wronskian and Glazer's differentiation of the carry are the external cues [ext:cole-dexter/absolute-shtuka@098bf2fe368b8a18e45175a13b8e16b3735e8bf1:research/heights/CUBIC-WRONSKIAN.md#L33-L76] [ext:elliotglazer/peano-proofs@20eae88614cac6b1868f13b03c220d1fc1d7207d:research/abc-three/attempt/arrays-next/notes/carry-rank.md#L5-L37]. [HYP] [unchecked] I adapt the connection, bounded derivative span, fixed divisor and cohomology argument of [si:gb21_o2b_20261227@46fc1ef7dd650e63585c6c6b13276010f5cb0e7439869c0f61e6e1158eae169a:paper/GB21-O2b.md#L51-L275], also [si:gb21_o2a_20261227@75ee44c74b17e0b0d64ed7561d89fb0b5ba175d66accdd20c95c5339d1afc817:MANUSCRIPT.md#L1-L13,L244-L309]. The elliptic question is [si:gb22_o3f_20261228@e0ae85d19cd12093310e84641e7d1792fa8ce4aa99585a65054a2f9629fa91c2:REPORT.md#L542-L632,L898-L919]. These SI pins are file SHA-256s under the scratch root. The advances claimed here are the relative logarithmic bundle, the pole estimate, uniform vanishing for the whole symmetric power and its use **before** polynomial readout. No special diagonal map, model theorem or arithmetic vanishing estimate enters the construction.

## The extension

Write $\Gamma$ for the elliptic cubic, $(z,x,y)$ for its bottom coordinates, $(a,b)$ for those of the Bézout pair and $\ell=az+by$. Use the following smooth surface $X$ and thickening $Y$.

| | $X$ | $Y$ in the same ambient space | $H,N$ | $D$ |
|---|---|---|---|---|
| S | the surface itself | $V(f_1^p,f_2^p)$ | hyperplane, $0$ | empty |
| E | $\Gamma\times\mathbf P^1$ | $V(F^p)$ in $\mathbf P^2\times\mathbf P^1$ | $(1,1),(0,1)$ | $\ell=0$ |

Letters for forms on the right denote reductions. $D$ is a smooth graph. Write $w$ for the constant function, homogenizing affine-linear functions in the upper digits. In (S) use only the five cone coordinates. In (E) use all five, writing primes for upper digits. For each row $f$ of $(f_1,f_2)$ or $(F,\ell)$ impose
\[
 r_f=C_f w+\sum_i f_i'{}^p\,y_i,\qquad
 C_f=(\widehat f^\varphi(x^p)-\widehat f(x)^p)/p\bmod p ,
\]
where $f_i'$ is the bottom partial derivative and $\varphi$ acts on lifted coefficients by Witt Frobenius. Form the integral quotient before reducing. Thus $r_f|_{w=1}$ is digit one. In (E) this row is for $\ell$, with the correction to $\ell-1$ made at the end.

Let $L$ be the quotient on $Y$ of $\mathcal O w\oplus\bigoplus_i\mathcal O(-p\deg x_i)y_i$ by the two rows, each from $\mathcal O(-p\deg f)$. Degrees are ordinary or bidegrees. The rows in the $y_i$ alone are independent by smoothness and, in (E), $(z,y)\ne(0,0)$. Take $E_Y=\ker(L\to\mathcal O)$ by $w\mapsto0$, $y_i\mapsto x_i^p$, with **minus** on the two Bézout slots in (E). Euler's identities give zero on the rows even on $Y$. These are bundles, with $E_Y$ of rank three. On $X$, putting $E=E_Y|_X$ and $\Phi$ for absolute Frobenius, we have
\[
 0\longrightarrow\mathcal O w\longrightarrow E\longrightarrow Q=\Phi^*M\longrightarrow0,
 \qquad M=\Omega_X^1(\log D).                                      \tag{1}
\]
For (S) this is conormal followed by Euler. For (E), before Frobenius take differentials on the two punctured cones modulo $dF,d\ell$. A representative $\theta$ in the kernel takes the same value $r$ on the two Euler fields. Send it to $\theta-r\,d\log\ell$. This kills $d\ell$, is horizontal for both scalings, and identifies the kernel with log forms. In charts with one coordinate from each block fixed to one, the two ordinary differentials and $d\log\ell$ have just the relation $d\ell=\ell\,d\log\ell$.

In (E), $M|_{\Gamma\times\{\alpha\}}$ is ample for **every** $\alpha$ in characteristic zero. It is an extension of $\mathcal O_\Gamma(1)$ by $\mathcal O_\Gamma$, by relative log differentials over $\Gamma$. A section of its dual is a pair of constant tangent fields $(v,t)$ on this fibre, required to be tangent to the graph along the **scheme** $\ell=0$. Restriction of the log tangent inclusion stays injective since the graph contains no fibre. In $Z=1$ use the invariant derivative $v_0(x)=2y,\ v_0(y)=3x^2$. A scalar multiple of $3x^2$ must be constant modulo $x^3-y_*^2-2$ for the fixed fibre value $y_*$. This forces both scalars zero, even for $x^3=0$. At infinity use $s=Z/Y,\ q=X/Y$, so $s=q^3-2s^3$. The derivative of $s$ along a generator is a unit times $q^2$ modulo $q^3$, again nonconstant. Thus the extension is nonsplit. It stays nonsplit on every finite cover of smooth curves by trace in characteristic zero. Any line quotient there of degree $\le0$ would split it or factor through a positive line. Nakai on the ruled surface now gives ampleness, since the tautological self-intersection is $3$. Consequently $M(b_0N)$ is ample for some fixed $b_0\ge0$ by relative ampleness. Use $b_0=0$ in (S). Spread out this ampleness and choose a fixed $a_0>0$ with $\operatorname{Sym}^{a_0}(M(b_0 N))(-H)$ globally generated in all the good fibres. All exclusions of primes below are finite.

## What prevents a small splitting

On the reduced surface use the logarithmic connection
\[
 \nabla w=0,\qquad
 \nabla y_i=-x_i^{p-1}dx_i\,w+
      {\bf1}_{i\text{ a Bézout slot in E}} x_i^p\,d\log\ell\, w .       \tag{2}
\]
Indeed $d C_f=\sum_i(f_i')^p x_i^{p-1}dx_i-f^{p-1}df$. In the $\ell$ row the extra term cancels the last term. The map to $\mathcal O$ is horizontal. Changing the two cone scales by $t,s$ adds, after removing the frame factors, $-x_i^p d\log t$ in the first block and $+x_i^p d\log t$ in the second. They cancel on the kernel. This also proves descent in (S) with just one scale.

Over the function field off $D$ choose two separating coordinates $u,v$ from a unit chart (one per factor in E). The corresponding upper ratios $U,V$, together with $w$, frame $E$. For example $U=(y_i-u^p y_j)/x_j^p$ for $u=x_i/x_j$. Their connection forms are $-u^{p-1}du\,w,-v^{p-1}dv\,w$. The $p$-th iterates for $\partial_u,\partial_v$ on the symmetric algebra are therefore
\[
                       w\partial_U,\qquad w\partial_V .                \tag{3}
\]
The base derivations have $p$-th power zero by separability, and $-(p-1)!=1$.

**Pole bound.** Take an integral curve $C$ of bounded $H$-degree $e$, arbitrary in (S), a fibre over $\mathbf P^1$ in (E). On its normalization of genus $h$, any nonzero map $E\to B$ to a line of degree $\delta$ which kills $w$ has $a_0\delta\ge pe$ by (1) and global generation. Otherwise divide the map by the image of $w$, a section with zero divisor $T$ of degree $\delta$. The resulting rational functional $\lambda(w)=1$ has
\[
 \nabla^\vee\lambda\in\operatorname{Hom}
 \big(Q,\Omega^1_{\widetilde C}(2T+D_{\rm red}')\big),\qquad
             2\delta+2h-2+\deg D_{\rm red}'\ \ge\ pe/a_0 .             \tag{4}
\]
Here $D_{\rm red}'$ is the reduced inverse boundary. The derivative cannot vanish. At the generic point take a separating ambient ratio $u$ on the curve. Horizontality would give $\partial_u\lambda(U)=-u^{p-1}$, impossible after $p-1$ more derivatives. This works also on a singular curve since the normalization is birational.

In particular $E|_C(-sH)$ is generated for $s=\lfloor p/(4a_0)\rfloor$ and all sufficiently large $p$ uniformly at bounded $e$. Indeed $H^1(C,E|_C(-(s+1)H))$ is zero by duality and (4) applied after pullback to $\omega_C((s+1)H)$ of degree $2p_a(C)-2+(s+1)e$. Curves here are Cartier and $p_a(C)$ is bounded by the plane degree bound via generic projection. Use regularity on $C$. Thus $S_j=\operatorname{Sym}^j E$ restricts to a quotient of copies of $\mathcal O_C(jsH)$. By restricting a putative Serre dual section to general hyperplanes in (S) or general vertical fibres in (E), for each fixed $B$ we obtain
\[
 H^2(X,S_j(tH+h'N))=0\quad (t\ge-Bp,\ h'\ge0,\ j\gg_B1).              \tag{5}
\]
Here and below the lower bound on $j$ is independent of $p$.

## Killing the global obstruction uniformly

**Claim.** For every fixed $C_0>0$ there is a fixed $m$ such that
\[
 H^1(X,S_m(tH+h'N))=0,\qquad S_m(tH+h'N)\ \text{is generated}           \tag{6}
\]
for $t\ge-C_0p$, $h'\ge c_m p$ with a fixed $c_m$ (zero in S). We may take all sufficiently large fixed $m$ and then $p$ sufficiently large depending on $m$. This order matters.

First record two uniform vanishings for the quotients $S_i/wS_{i-1}=\operatorname{Sym}^i Q$. For $h'\ge b_0ip$ their higher cohomology at twist $(t,h')$ in the basis $H,N$ vanishes

* for $t\ge-Cp$ and $i\ge i_0(C)$, for each fixed $C$,
* for $t\ge T_0p$ and **all** $i\ge0$, for fixed $T_0$.

Indeed the projection formula tensors $\operatorname{Sym}^i(M(b_0N))$ with $\Phi_*\mathcal O(tH+(h'-b_0ip)N)$. The latter sheaf has bounded regularity relative to $H$, since testing at twist $l$ adds $plH$ inside Frobenius. Positive twists of the structure sheaf have uniform higher vanishing here by the complete intersection resolution or the product formula for cohomology. An $l$-regular sheaf is a quotient of copies of $\mathcal O(-lH)$. Its evaluation kernel is $(l+c)$-regular for $c=\max(1,\operatorname{reg}\mathcal O_X)$ by surjectivity on sections at $l$ (hence also in all higher degrees by regularity) and the cohomology sequence. Use copies of $\mathcal O(-(l+c)H)$ to cover that kernel. Two steps suffice on a surface. Apply Serre vanishing on the projective bundle of $M(b_0N)$, uniformly by relative Serre vanishing on the spread. For the finitely many small $i$ one can take $l$ arbitrarily negative by raising $T_0$, and use Serre vanishing on $X$. The second assertion passes to $S_j$ when $h'\ge b_0jp$ by the filtration.

Take $C=C_0+2$. There is a fixed $l_0$ and a system of homogeneous derivations on the cones of degree $l_0H$ which span tangent directions off $D$ and act by (2) on sections of any twist, raising the twist by $l_0H$. Use the signed maximal-minor syzygies of the gradient matrix on the first cone (choose a pivot and one more column), and in (E) the ordinary partials on the second cone. Multiply in (E) by $\ell$ to clear the log pole, and pad to the same degree by all monomials. On local homogeneous fractions use the product rule. Tangency, the row identities and homogeneity make the result a regular section, also at a zero of the pivot. This description avoids choosing a connection on an arbitrary twist.

Choose $A>C+T_0+2l_0+2$. For some fixed $d$ and $B_1\ge0$ there is a nonzero
\[
                       s_0\in H^0(S_d(-ApH+B_1pN)).
\]
In fact (5) kills $H^2$. For formal roots $u,v$ of $M$, the coefficient of $p^2$ in Riemann–Roch is the intersection number
\[
             \tfrac12 \sum_{i+j\le d}(iu+jv-AH+B_1N)^2 .
\]
In (S) put $B_1=0$. The leading term in $d$ is $d^4(c_1^2-c_2)(M)/24>0$, the positivity being the tautological top intersection. In (E) the coefficient of $B_1$ is $\binom{d+2}{2}(d-3A)$ since $M$ has fibre degree three, $H.N=3$, $N^2=0$. Take $d$ large first, then $B_1$ large. All lower coefficients in $p$ are fixed.

Work generically and take the span of words in the above operators on $s_0$ through length $r=\binom{d+2}2$. It has stabilized by dimension and Leibniz, so is stable under both coordinate connections after trivializing the twists. Changing a homogeneous lift only contributes a scalar there. By (3) it contains $w^d$, by differentiating a nonzero term of largest total upper degree, since $p>d$. Only $r$ ordinary steps have been paid for.

For clarity on the degree of the determinant, $S_d^\vee(cpH)$ is generated for a fixed $c>A$. The dual of $L$ is the kernel of a two-row matrix. The same pivot syzygies, padded to a common twist, span it everywhere. Restrict to $E$ and take products, using $p>d$ for the symmetric dual. Take a basis $s_j$ of the stabilized span among the words, padding to a common twist $t_*H+B_1pN$ with $t_*=-Ap+rl_0$. Pair with enough of these dual sections to get an invertible square minor. Cramer's rule, valid globally by density, gives
\[
                 P w^d=\sum_j M_j s_j,\quad P\ne0,\quad
                 P\in H^0(\mathcal O(bH+b'N)),\quad 0\le b,b'=O(p).
                                                                    \tag{7}
\]
The cofactor replacing column $j$ by $w^d$ has precisely the complementary twist. Apply all words of length $<p$ to (7), padding their left sides by all monomials to one common class $J=b_2H+b'N$ with $b_2=b+(p-1)l_0$. The resulting $P_iw^d$ are sums of scalar multiples of sections of $S_d(t_jH+B_1pN)$ with $t_j\le-(C+T_0)p$. The notation $P_i$ here denotes the differentiated scalar factors. Their fixed divisor $G$ has **bounded reduced degree**, measured against $H$. Off $D$, a component of multiplicity $v<p$ in $P$ disappears on differentiating $v$ times transversely at a general smooth point, because $v!\ne0$. The components left there each used at least $p$ of the original degree. Include $D$ once in the reduced bound. We retain all multiplicities in $G$, with $G.H=O(p)$.

Set $\mathcal F=S_n(tH+h'N)$, $t\ge-Cp$. Choose $n$ sufficiently large independently of $p$, and then allow $h'$ at least a sufficiently large fixed multiple of $p$ in (E). We have $H^1(G,\mathcal F|_G)=0$. Filter by individual reduced components $C'$ including repetitions. Each layer has the additional twist $-G_{\rm prev}|_{C'}$ of degree bounded in absolute value by a constant times $p$. Indeed each component has bounded degree and genus, distinct intersections are bounded by Bézout, and self-intersections by adjunction. In (S) and on vertical fibres in (E), generation after subtracting $sH$ on $E|_{C'}$ makes each layer a quotient of lines of degree above $2p_a(C')-2$ once $n$ is large. On any other component $N.C'\ge1$. There $E(cpH)|_{C'}$ is generated for fixed large $c$ by lifting generators of $Q(cpH)$ in (1), since $M(cH)$ is generated and $H^1(C',\mathcal O(cpH))=0$. Thus $h'$ can pay even $ncpH.C'$ and all preceding components. This proves the vanishing without a reducedness assumption.

Take two linear combinations $P_1,P_2$ with no common component after removing $G$, possible by avoiding the components of the first residual divisor. The map
\[
          H^1(\mathcal F(-J))^{\oplus2}\xrightarrow{(P_1,P_2)}
                          H^1(\mathcal F)
\]
is onto. The underlying sheaf map has image is $\mathcal F(-G)I_Z$ for a finite residual scheme $Z$ (possibly empty), and the kernel is $\mathcal F(-2J+G)$. The kernel has zero $H^2$ by (5) applied before adding the effective $G$ (the quotient is supported in dimension one), choosing $n$ with the now known bound on $b_2/p$ and $h'\ge2b'$ in (E). The finite scheme and the just proved $H^1$ on $G$ give the remaining surjections.

Multiply by $w^d$. Each composite is zero on $H^1$ by (7) and its derivatives. Multiply **first** by the scalar cofactor, passing through
$S_n((t-t_j)H+(h'-B_1p)N)$, which has zero $H^1$ by the positive-twist assertion, then by the corresponding section. Hence $w^d$ induces the zero map. But it also induces a surjection onto $H^1(S_{n+d}(tH+h'N))$ by the first quotient vanishing for $i=n+1,\ldots,n+d$. In (E) take $h'\ge(B_1+b_0(n+d))p$ as well. This proves the required zero for $m=n+d$. Regularity using (5) and the two reserved twists proves generation. This proves (6).

## From (6) to the actual members

Use (6) with $C_0=5+d_1+d_2$ in (S), $C_0=6$ in (E). On $Y$ take $\operatorname{Sym}^m E_Y$ at twist $-2p$ in (S), $(-2p,\eta p)$ in (E) with $\eta$ a sufficiently large fixed integer. Every section on $X$ lifts. The filtration by the bottom ideal has as graded factors the restrictions with the added twists $-i d_1-j d_2$, $0\le i,j<p$, or $(-3i,0)$, $0\le i<p$, respectively. This follows from regular sequences, locally the monomials in the regular parameters modulo their individual $p$-th powers. All the required $H^1$ vanish by (6). In particular at **any** reduced point one can prescribe the value $w^m$ after trivializing the twist.

Include into $\operatorname{Sym}^m L$. Multiply such a lifted section by $x_i^{gp}$ for every cone coordinate in (S) or $z^{gp},y^{gp}$ in (E). Choose polynomial representatives $Q_i$ in the formal letters. They have raw degree $g-2$ in (S) or bidegree $(g-2,\eta)$ in (E), dividing ordinary graded degrees by $p$ and counting upper variables with degree $p$. Before setting $w=1$,
\[
   x_j^{gp}Q_i-x_i^{gp}Q_j\ \in\
   (f_1^p,f_2^p,r_{f_1},r_{f_2})\quad\text{or}\quad (F^p,r_F,r_\ell).    \tag{8}
\]
Indeed the degree-$m$ symmetric presentation is the two-row Koszul complex (the rows are locally independent linear forms), with terms in fibre degrees $m,m-1,m-2$. Resolve its ambient line bundles by the bottom powers. All resulting line twists are nonnegative if, for example, $g-2\ge m+2(d_1+d_2)+8$ in (S), $g-2\ge m+8$ and $\eta\ge m+2$ in (E). The largest shift on the first factor in (E) is bounded by $(m+3+3+1)p$. Thus higher cohomology of the terms vanishes by projective space cohomology and Künneth. Equivalently first restrict each term to $Y$ with surjection on sections, then take sections of the symmetric presentation. Both polynomial representation and generation of the kernel follow, also at the larger twist of (8). No saturation of the digit ideal occurs.

Put $w=1$. In (S) set $P_i=Q_i$. In (E) write $e=\ell-1$ and
\[
 h(\ell)=\big(\ell^p-1-(\ell-1)^p\big)/p\bmod p.
\]
Use the integer polynomial. In $Q_i$ substitute $a'\mapsto a'+a^p h(\ell)$, $b'\mapsto b'+b^p h(\ell)$. Replace each **whole** power $h^v$ in the expansion by its remainder modulo $e^p$. Call the result $P_i$. This sends $r_\ell$ to $r_\ell+\ell^p h\equiv r_{\ell-1}$ modulo $e^p$. The extra degree in either block is at most $p-1$ **once**, even in a product of $m$ upper digits. Thus the cone and Bézout raw degrees are at most $g-1,\eta+1$. On solutions $h(1)=0$. Formula (8) now holds modulo the genuine rows with $e^p$ included.

Here are explicit cofactor and stage budgets. Take $\epsilon=\min(1/224,1/(8(\eta+1)))$ in (E). Each $P_i$ has light weight $\le \gamma$, since in (E) $(g-1)/4+(\eta+1)\epsilon\le g/4-1/8$. Let $I$ be the indexed set of five or two coordinates above, $s=|I|(g-1)+1$, and $R=\sum_{i\in I}a_i x_i-1$ the bottom Bézout row. Group monomials to write
\[
 (1+R)^{ps}=\sum_{i\in I} B_i x_i^{gp},\quad
 P_u=x_u^{gp}\sum_i B_iP_i+\sum_i B_i(x_i^{gp}P_u-x_u^{gp}P_i)
                   +(1-(1+R)^{ps})P_u.                              \tag{9}
\]
Here $B_i$ have raw degree $2s-g$ and the last difference is a multiple of $R^p$. In (8) the homogeneous total raw degrees of the identities are at most $2g+\eta$ (set $\eta=0$ in S). In (E) a separate expansion of $m$ corrected slots can cost nearly $2m$ extra raw units. Work with a dummy $h$ first and take remainders of its powers **after multiplication**. More explicitly put $H_v=\operatorname{rem}_{e^p} h^v$. The only nontrivial relation product is $r_\ell$ times a multiplier with substituted terms $T_v h^v$. Its contribution becomes
\[
 \sum_v T_v(r_\ell H_v+\ell^p H_{v+1})
 =\sum_v T_v\big(r_{\ell-1} H_v+\ell^p H_{v+1}-h H_v\big).
\]
The last two terms in the parentheses together are divisible by $e^p$ and have ordinary total degree $\le4p$. The $T_v$ have no extra degree as $a^p,b^p$ replace upper letters. All cofactors of (8) thus cost at most $2g+\eta+4$ raw units. Choose $k$ above all prime exclusions, $m$, the input sizes, $8$ and $2s+3g+\eta+10$. All multipliers in (9) cost $\le k$.

These generators have source weight exactly one, using the $p$-th power of each bottom row and single upper rows. Hence (9) is the actual first-stage certificate. At a solution with unit stage choose the section with prescribed value $w^m$. Then $P_u$ evaluates to the nonzero stage power times a unit. If the stage is zero every member vanishes by definition. For construction one can solve the linear system (8) with homogeneous multipliers and take a basis, then make the correction above before (9). The proof shows this search space suffices.

**Arithmetic content, conditional on C.** Write $h_\infty$ for log max of one and the house, $\nu$ for log absolute norm divided by field degree on nonzero integers of the field. Let $J>0$ dominate the field floor $Q((1+\log [K:\mathbf Q])^Q+\log|\mathrm{disc}(K)|/[K:\mathbf Q])$, $Q$ times the maximum coefficient height, and each coordinate height divided by its weight. Use the field criterion at this $k,Q,J$ with nonzero stage and modulus the stage itself, of $\nu\le J/4$. It forces
\[
 \nu(X_u)<\big(1/4-(1/8-1/k)/g\big)J .
\]
Otherwise its prime would be a common zero with unit stage. In (E) this is a height inequality for points integral off the moving line, with $J$ paying $\max(h_\infty(A),h_\infty(B))/\epsilon$. It gives no Wieferich alternative on the Teichmüller slice. It does not by itself compare the house to the norm or remove the field floor. Nothing here proves C, eliminates C on rows 14 or 39, supplies the two-field wrappers on 40–41, or changes the 41/41 conditional count.

**Over $\mathbf Q$, U alone gives a height bound on the whole surface (S).** Fix integral equations, let $H_f$ be the maximum coefficient log height and take a primitive integral representative of a rational point with largest absolute entry $M\ge1$. Bézout gives a row of height $\le\log(3M)$. Indeed reduce the four nonpivot coefficients modulo $M$ to absolute values $\le M/2$ and solve for the pivot coefficient, of absolute value $\le 2M+1/M$. Use the **positive** signed pivot polynomial as the singleton test, with modulus $M$. Its sign changes only a nonzero scalar in (9). In U take size $a=10$, $s=1,n=2$ and denote the two budget parameters by $J_0,Q$. With $\delta=1/8-1/k$,
\[
      \log(3M)<\max\{J_0/4,\ QH_f/4,\ g\log3/(4\delta)\}.
\]
Otherwise $J=4\log(3M)$ passes the coefficient and coordinate tests and $g\log M/J\ge g/4-\delta$. Coprimality is vacuous for a singleton. U would give a prime with unit pivot and all members zero. This is conditional finiteness on the fixed surface, with the same ineffective choice of $k$.

[EXTERNAL-HYP] [unchecked] Exact interface [ext:AndrewVSutherland/alpoge-anon-claude@d4095ece07abc1a29b3b774a14932f72dc158b13:projects/06-vojta/src/P/AbcPolynomialMethod/AllDegreesAbc/ArithmeticAllDegreesFormCondition.lean#L12-L40,L55-L61]. In the same pinned directory see `WittCoordinatePolynomials/DepRestrictSupport.lean` lines 34–45, 69–70 and 89, `SubspaceAuxiliaryPolynomial/RulesDep.lean` lines 98–120, `DerivativeIdealElimination/GrpOver.lean` line 18 and `AllDegreesAbc/AllDegrees.lean` lines 7–10. The field test here is `ArithmeticAllDegreesFormCondition_6`. For U see [ext:AndrewVSutherland/alpoge-anon-claude@d4095ece07abc1a29b3b774a14932f72dc158b13:projects/06-vojta/src/P/AbcPolynomialMethod/AbcOverRationals/TripleLogb.lean#L30-L33] and `RationalAbcTheorem.lean` lines 32–33 in that directory. The common-zero result itself uses just the definitions.

## Cheapest falsifier and the sharp small case

Test (4) where the two blocks split on a curve. A map with $\lambda(w)\ne0$ **one twist too early** kills the uniform argument. Before elimination I predicted no map at twist two and exactly the $xyz$ direction at twist three, at $p=7$. Use
\[
 x^4+y^4+z^4+u^4+v^4=ux^2+vy^2+u^3+v^3=0,\qquad C=\{u=v=0\}.
\]
Only smoothness along $C$ matters. The gradients there live in disjoint blocks, the second one with components $x^2,y^2$. The conormal calculation gives $\Omega_X|_C=\mathcal O_C(1)^2$, one summand by adjunction on the plane quartic, one by quotienting $\mathcal O_C(-1)^2$ by $\mathcal O_C(-3)$. No global ampleness of this small surface is assumed. Here $e=4,\ h=3,\ a_0=1$ on the curve, so $2\delta+4\ge28$. Equality allows $\mathcal O_C(3)$.

Explicitly, put $f=x^4+y^4+z^4$. A possible image $A$ of $w$ in $\mathcal O_C(t)$ is precisely a degree-$t$ form annihilating the carry
$C_f=(x^{28}+y^{28}+z^{28}-f^7)/7\bmod7$
in $\mathbf F_7[x,y,z]/(f,x^{21},y^{21},z^{21})$ for $t=2,3$. Indeed the map extends from the Euler kernel to $L$ since $H^1(\mathcal O_C(t))=0$. The second row has zero carry here, its two new components can be set to zero, and the remaining linear equation has coefficients $4x^{21},4y^{21},4z^{21}$. No map killing $w$ exists at these degrees.

**Computed, exact.** In degrees $30,31$ respectively the ambient dimensions were $496,528$. Ranks before adding carry columns were $474,510$ and after were $480,519$. Thus the increments were **6/6 and 9/10**, with only $xyz$ lost. For a direct check put $U=x^4,V=y^4,W=z^4$. Modulo $(U+V+W,U^5,V^5)$ the carry equals $4UV W^5$, so multiplying by $xyz$ kills it. Erasing the carry gave increments $0,0$. This witnesses sharpness of (4) and tests no asymptotic vanishing by itself. The fastest separate attack on (E) is the triple fibre at infinity above. Replacing its length-three ring by its reduced point spuriously permits the invariant derivative.

Reproduction from the SI root, using only integer arithmetic and sparse elimination.

```sh
python3 -B tools/memcap.py --limit-mb 8000 -- python3 -IB - <<'PY'
from math import factorial
p=7
def mons(n):
    return [(x,y,n-x-y) for x in range(n+1) for y in range(n+1-x)]
def add(a,b):
    return tuple(i+j for i,j in zip(a,b))
def times(a,i):
    return tuple(i*v for v in a)
def unit(i,d):
    return tuple(d*int(i==j) for j in range(3))
def mink(A,B):
    return {add(a,b):v for a in A for b,v in B.items()}
trueCarry={times(a,4):(-factorial(p)//(factorial(a[0])*factorial(a[1])*factorial(a[2]))//p)%p for a in mons(p) if p not in a}
eq={unit(i,4):1 for i in range(3)}
def check(t,carry):
    index={m:i for i,m in enumerate(mons(4*p+t))}
    piv={}
    def insert(D):
        v={index[m]:c%p for m,c in D.items() if c%p}
        while v:
            k=max(v)
            if k not in piv:
                u=pow(v[k],-1,p)
                piv[k]={i:a*u%p for i,a in v.items()}
                return 1
            u=v[k]
            for i,b in piv[k].items():
                a=(v.get(i,0)-u*b)%p
                if a:v[i]=a
                else:v.pop(i,None)
        return 0
    for m in mons(4*p+t-4):insert(mink([m],eq))
    for i in range(3):
        for m in mons(p+t):insert({add(m,unit(i,3*p)):4})
    r=len(piv)
    killed=[m for m in mons(t) if not insert(mink([m],carry))]
    return (len(index),r,len(piv),len(piv)-r,len(mons(t)),killed)
for t in (2,3):
    print(t,check(t,trueCarry))
    print('erase',t,check(t,{})[:5])
PY
```

## Sweep handback

SI reference tree `cc878c5e40b12838e2f6dca8a5ac2a89168730a9`, before parallel updates. The Brox staging files and provisional r8 are outside that tree. Local pins are SHA-256s of the bytes read. [si:SI@cc878c5e40:attacks/wave-20/ACTIVE_ERRATA.md#L2148-L2152] and [si:SI@cc878c5e40:PLAN.md#L29] separate the five-input decision from the earlier four-input count. Problem statements [si:partner_fable_gb23_opengen_r6_20261228@13e1da96a5fefbb55730e24539dc6def324ca9f193f55eb15a6672b74b62a0f9:briefs/GB23-O2.md] and [si:partner_fable_gb23_opengen_r6_20261228@f53d5758e0dc5d56c02c2a171139b5758872a6f3d463d2b0a650c1a40fd3ffce:briefs/GB23-O3.md]. External reports below are [EXTERNAL-HYP] [unchecked]. Dry means no transfer identified for this map.

* **#4 DRY.** [si:SI@cc878c5e40:attacks/wave-20/astra63_w20_intake3_batch_a_379_deepmind_g01_g05.md#L34-L60] prices the three-site diagonal after two errors. The cluster restrictions in [si:SI@cc878c5e40:attacks/wave-23/fable52_w23_track2_dreaming_e5r3.md] through [si:SI@cc878c5e40:attacks/wave-23/fable52_w23_track2_dreaming_e5r6.md] and [si:SI@cc878c5e40:attacks/wave-24/fable52_w24_track2_dreaming_e5r7.md] with draft [si:local@d4cf4dd93522c8d84d0e5c895de8527d7a371f4123bb967391d18e5c9be2c4f4:attacks/wave-24/fable52_w24_track2_dreaming_e5r8.md#L101-L155] supply crossed wires **out of** a different tensor (guards E439–449, E709, E778–782). Neither supplies the inexpensive cover **of** $(\operatorname{Sym}^2\mathbf C^2)^{\otimes N}$ needed at $T(1)$ [si:gb3/gb3_r2_tmp@463c77e611a0da22b1f2795e9a05462b33ff65aead4bdd8dbf73a8ca926296db:assistant_pos136_completed.md#L20-L26]. [si:SI@cc878c5e40:attacks/persistent/astra63_wall1_common_theory/CP-W1-028.md] through [si:SI@cc878c5e40:attacks/persistent/astra63_wall1_common_theory/CP-W1-043.md] separate field preparation, interpolation and integral marks. The marked product in 030 omits the moving graph. The split in 043 gives neither the arithmetic height nor the required joint rank.
* **#5 LIVE for Dexter, remainder DRY.** [si:SI@cc878c5e40:tools/EXTERNAL_WATCHLIST.json#L33-L203] The useful operation is (3), independent of the finite obstruction assumed by `research/heights/SQUARE-PROBES.md` at the Dexter pin. Screened all eight [si:local-list@693f562f55b7999c147e1ec3e4f2f4fb1b99003f597c61102458c384a9d56f66:attacks/persistent/private-transfer-archive/MC-brox-*.md] (SHA-256 of concatenated binary file SHA-256s in path order). [si:local@8780f2cda6c4ba5012fd581c539a67ffd981aa21385e6b305f329da7e0aa22bd:attacks/persistent/private-transfer-archive/MC-brox-cotangent-lifts.md#L30-L52] computes two homotopy ideals. [si:local@8f996c7eca1b1c7781174c3eadb5e099cc3763729ae5cae79b028a035f275ff4:attacks/persistent/private-transfer-archive/MC-brox-selector-cuts.md#L28-L72] needs eligible rank and a common kernel on the cut in [ext:JoseBrox/Absolute-shtukas-reverse-engineering@46e96f931974e0c58b866f562da6e9ad4ae8eefe:research/all-degree-vojta/CP-S11-fixed-cut-approximation.md#L87-L95]. Neither supplies a section of (1) or the decoder saving. [ext:JoseBrox/Absolute-shtukas-reverse-engineering@0d000f33c9d0f55e98e41bf589b9e6a0c1c27074:checkpoints/CP-IR69-tensor-polygon.md#L5-L14] retains the base subspace bound. [ext:JoseBrox/Absolute-shtukas-reverse-engineering@a0264cb2ce8edafbd88fd6159a2f4c7fbc0a6e89:checkpoints/CP-IR72-marked-surface.md#L5-L9] gives a lower example. [ext:ryzfsu/abc-log-bound-subexponential@7629a771c6f35598f1c56d32a5f13fb521e2ede0:Subexp/S5_Determinant/SimplexCharacterMinor.lean#L42-L52] gives divisibility even for zero minors [si:SI@cc878c5e40:attacks/wave-22/astra63_w22_intake_2055z_tgfqt_ryzfsu.md#L99]. GB23-O1 needs relative ranks for a joint grid with two deep indices.
* **#6 DRY on available objects.** [ext:eliottcassidy2000/absolute-shtuka@777d4d3da56d6f03ae2c799189c0476e0af3dd5f:research/heraclitus-sum-ef-sharp-erased-depth-collision-20261226.md] [ext:eliottcassidy2000/absolute-shtuka@5a73148e3d070b50bec6f7a452b00c8ae1def1e8:sources/project01-w794760-w296597-branch-norm-restriction-smith-defect.md] [ext:eliottcassidy2000/absolute-shtuka@945b0dfdff8a8886098a64a6fd654c82c21ea10c:notes/tame-inertia-marked-frobenius-orbit-lift-tariff-20261227.md] distinguish $(e,f)$, integral norm defect and source orbit periods. The marked orbit can be fixed while its lifts are exchanged ($e=8,g=t=2,Q=3$). This supplies no common field of definition for the cutting equations. [ext:1337isnot1337/alpoge-lean-deobfuscated@466436c2f80e9fd13e0ffb789700cc4c1344e404:Guides/EffectiveFaltings.md#L576-L588] [ext:1337isnot1337/alpoge-lean-deobfuscated@115e6b0ffd75c57bae06966d1e9147459d038e63:Guides/EffectiveFaltings.md#L491-L506] glue ordinary differentials. They do not price the compositum. [ext:jimjamzola/rh-alpoge-reconstruction@cb0d8c7c4e887494fb10ea1444f18275478858c7:audit/period_map_rank_defect/README.md#L1-L35] sums ranks word by word. [ext:jimjamzola/rh-alpoge-reconstruction@8f0c475fdc0e9d22bb39ae872e7c7b17fe433894:audit/period_map_correspondence/unified_terminal/README.md#L1-L13] leaves comparison open. [ext:shivakintali/shivakintali.github.io@6de4c99e6c40b102489f022a67a59ad0a4d0ae26:papers/OddZeta2by3.pdf#A.2] Lemmas 10–12 discount the covolume by the gcd **after** independence, with even exponents in the block saving. None gives the grid rank or constructs G.
* **#6 replay coverage.** All 99 reachable Dec 20–27 UTC commits in the replay mirror are merges with second parent `3c375647699e92bb3e6acb1ab90f45830f895843`. Scanned their differences from that parent for changed files and declaration lines, 97 distinct files. Example [ext:rohanarun/alpoge-rh-replay@71f7f16e0809fc4fd0583ad933db61dab8cd7b21:grh/src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean] adds `thetaAmax_algebraMap`. The two combined differences touch `FitTwistsExist` and `FirstFactors`. Earlier [ext:rohanarun/alpoge-rh-replay@5399a110b08f35f9693cdc8384c4b51a159fed33:grh/notes/gram-ratio-local-divisibility.md#L100-L116] conditions on common twists. No completeness claim about uncaptured branches. Stage 0 reported `output_too_large`, 41 failures at 07:34Z.
* **#7 LIVE for the carry derivative only.** Glazer's nonzero-root count gives no two-coordinate relative minors. [ext:TauCetiProject/TauCetiRoadmapJobs@bc007d61e7013d8c627fa41af758d3936d5b5649:packages/GaussianModelsFromPlanarPricesPartII/target.md#L460-L479] routes existence through base 6.5, [ext:skippyssk/RationalTensorBridge@0bed253fbf8f3e26fa6c981732eaaa0dfbd49de0:ActualHome.lean#L49-L69] transports supplied prices. Neither furnishes a fresh flat, a separation at $T(1)$, or a replacement for G in G to H. [ext:Pham@13e86a64db9daeb5e79dad4d69e90b9b381b96f4fa389c784a4b7ae91e6c6d9c:papers/pham_20261220_quadratic_vojta_floor_2612.04762v1.pdf#sec3] Theorem 1.5 keeps the quadratic discriminant cost. The wider Dec 21 inventory received a topic screen only.

**SWEPT_ARCHIVE.tsv candidates** (source_ref, outcome, one_line_summary)

```tsv
#4 SI@cc878c5e40 intake3/e5r3-8/CP028-043	DRY	Crossed wires and marked readouts leave the T(1) cover and joint grid open.
#5 Dexter@098bf2fe36 CUBIC-WRONSKIAN	FAST-AUDIT	NOTE-002 uses horizontal derivatives to force a pure power on both surfaces.
#5 Brox IR69/72/S11 + MC-brox + ryzfsu@7629a771	DRY	No field upper bound, common selector saving or relative grid rank.
#6 Dec20-27 five local mirrors	DRY	Reachable replay merges and named notes screened. Missing remote refs unassessed.
#7 Glazer@20eae88614 carry-rank	FAST-AUDIT	NOTE-002 uses the carry derivative in a logarithmic extension.
#7 TauCeti@bc007d61e7/skippyssk@0bed253fbf/Pham@13e86a64db	DRY	No replacement for G or the field floor.
```

**next_sweep** — Audit (6) and the replacement of $r_\ell$ in (8) first. Then replace the cubic pencil by a map $f$ from an elliptic curve to $\mathbf P^1$. The precise test is whether $df(v)$ for an invariant vector field is ever constant on a full scheme fibre in a target coordinate. Only those fibres can defeat the relative ampleness step.
