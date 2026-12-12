# Split fourth powers, the two depth-four marks and an audit of the exceptional fibres

Wave 20 · Lane 4, round 2 · 12 December 2026 · [verifier](../checks/astra63_w20_lane4_r2_exceptional_b_r8_depth4_and_48342cf_check.py). **Gate C delta 0/6. Research leverage HIGH.** Paper deductions and finite arithmetic, not formal certification. Baselines: [round one](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L292-L310) at `df5697dc6ed70766f6224fe505139f9fd9dfa47b`, *handoff* *(private archive)* at `48342cfceaccaf6d3a14db5b51987f826059df2d`. Only the cited parts are audited.

**Decision.** Four, not eight, already attains the split minimum. Saturating the power can save a positive fraction of height even on $B=r^8$, but at odd primes the entire extra gain there must come from $c$. At depth four the two later marks for a prime start are an irreducible quartic and an irreducible degree-16 polynomial **on each initial branch**. A single explicit direction below spends both earlier signs; it gives strictly negative log norm on both branches for 223 of the 256 tested primes, on at least one for 235. I do not get an almost-all theorem at depth four. Sections 3–4 give the thresholds where a large-square estimate would change this verdict. The unconditional dyadic calculation also improves the twist transfer from constant loss **per power** to constant loss **in total** on the odd-order slice.

## List B — proofs, explicit reductions and finite certificates

### 1. Normalizations, no degree assumption smuggled into averaging

Use $M(U)=(1-U)^2/(2(1+U^2))$, $z_{i-1}=M(u_i)$, $z_i=1-u_i^4$, $d_i=1-2z_i$, $K_i=\mathbb Q(u_1,\ldots,u_i)$, $L_n=K_n(t)$, $t^4=z_n$. Work off stopped paths. Write $D_L=\log|\Delta_L|/[L:\mathbb Q]$, $\ell_w=\log Nw/[L:\mathbb Q]$, $w(\pi_w)=1$; in local tables divide orders by the absolute index so $v(q)=1$ at rational prime $q$. For the **old mark** $u_n$ let

$$I_j(L)=((\mathcal O_L+u_n\mathcal O_L)^{-1}\mathfrak D_L^{-1})^j,
\qquad \lambda_j=\min_{0\ne x\in I_j}\|x\|_j,\qquad
\|x\|_j=\max_\sigma |\sigma x|\max(1,|\sigma u_n|)^j.$$

For any such $x$, $j^{-1}\log\|x\|_j=h(u_n)-D_L+\log N((x)/I_j)/(j[L:\mathbb Q])$ **plus** the difference of maximum and mean log weighted size per power. This is the product formula; both extra terms are nonnegative. Writing $a_w=\max(0,-w(u_n))$, the spent different is $B_w=(a_w-w(x)/j)_+$, not the negative part of $w(x)/j$ alone. In particular $j^{-1}\log\|x\|_j\ge h(u_n)-\sum B_w\ell_w$.

Take $u_1=a/b$ in lowest positive odd terms; these letters are local to this coordinate, **not** the summands. The two applications are $(a,b)=(B-4,B+4)$ in either order and $(p,1),(1,p)$ for odd prime $p$. Set $m=2^{n+1}$ (one rational first branch), $\nu=v_2(a^4-b^4)$. The half-mark numerators for $j=1,2$ are

$$F=|2a^4-b^4|,\quad G=|(2a^4-b^4)^4-128a^4(b^4-a^4)b^8|
=|(4a^8-4a^4b^4+17b^8)^2-288b^{16}|. \tag{1}$$

Indeed $z_{i+1}$ has quadratic $Z^2-S_iZ+S_i$, $S_i=-64z_i(1-z_i)/d_i^4$; $N(d_2)=1+2S_1$. The odd supports of $ab(a^4-b^4)$, $F$, $G$ are disjoint. At $q\mid G$ only **one** of the two places of the quadratic $K_2$ meets the mark: $z_2=1/2$ is a simple root of the reduced quadratic since $S_1=-1/2$, derivative $3/2$, and $3\nmid G$ (check fourth powers modulo 3). Its order is exactly $v_q(G)$. No squarefree-norm inference is needed.

For the prime starts an odd prime divides $p^4-1$ to odd order. Otherwise $p^2+1=2s^2$ and $p^2-1=2^e t^2$; $e$ cannot be even since $p^2-1$ is not square, and if odd then $p^4-1$ is square, again impossible. At such an odd prime the zero of $z_1$ is halved at each quadratic and divided by four at the end. This forces degree $m$ of every terminal path over its rational first root. The two first roots still give **different tests**. For the $B$ family, full degree follows instead at 2.

### 1.1 Wild calculation in all depths

For **every odd $\nu$** in these rational starts, the following are exact:

$$v_2(z_i)=6+(\nu-6)/2^{i-1},\qquad [L_n:\mathbb Q]=m,\qquad v_2(\Delta_{L_n})=(n+2)m-1.\tag{2}$$

All $u_i,d_i$ are units there by the reciprocal equation $u_{i+1}+u_{i+1}^{-1}=2/d_i$. Use $1-u_{i+1}^4=\pm8u_{i+1}^2\sqrt{z_i(1-z_i)}/d_i^2$. The reduced denominators of the orders force total ramification at each step, including the terminal fourth root. Over $K_i$ let $e=2^{i-1}$, $J=e(6+v_2(z_i))$ odd. The quadratic for $z_{i+1}$ has discriminant of order $J+2e$ in $K_i$, since $v_2(S_i)>2$. Dividing its second basis vector by $\pi^{(J-1)/2}$ gives an integral basis: distinct valuation classes preclude cancellations. Thus the relative different exponent is $2e+1$. In the final quartic put $e=2^{n-1}$ and $J=e v_2(z_n)$ odd. The basis $t^i/\pi^{\lfloor iJ/4\rfloor}$, $0\le i<4$, similarly subtracts $3(J-1)$ from the power-basis discriminant exponent $8e+3J$. Add $(2e+1)/(2e)$ through the quadratics and $(8e+3)/(4e)$ at the end. This proves (2). There are no analogous assumptions on the even-$\nu$ examples below.

At $B$ odd, $c=B^2+16$, $z_0=16/c$ gives $z_1=\pm32Bc/b^4$, so $\nu=5$. In degree eight $s=-64z_1(1-z_1)/d_1^4$ has order 11 and $t^8-st^4+s=0$. In integral upstairs units the derivative order is 101 and $\sum_{i=0}^7\lfloor11i/8\rfloor=35$; hence **31**, not 11 or 101, is the different exponent. The opposite sign of $s$ fails the original equations. In depths 3 and 4 the exponents are **79, 191**.

### 1.2 Transfer, including the constant field twist

*TRANSFER 7–43* *(private archive)* is correct. No rational first root or full degree is needed here. With $u=u_n,w=t^2,v=(1+2u^2w)/d_n$, one has $w=(d_nv-1)/(2u^2)$ and $1-v^4=-2w(2uv/d_n)^2$ by substitution. Thus, with $E=K_{n+1}$, $L_n=E(\sqrt w)$, $K_{n+2}=E(\sqrt{-2w})$. Their composita with $\alpha=\sqrt{-2}$ coincide, say $C$. A given next root fixes the sign of $w$; this is not a comparison of unrelated continuations. If quadratic, either extension to $C$ has discriminant dividing $(8)$ and different containing $(2\alpha)$ by the order generated by $\alpha$. Transitivity gives equal odd normalized discriminants and absolute difference at most $3\log 2/2$ in total.

Extend a section to $I_j(C)$, then descend to the other field $A$. The factor $(2\alpha)^{j-1}$ puts it in $I_j(A)\mathcal O_C\mathfrak D_{C/A}^{-1}$. Trace with $1,\alpha$ gives two integral candidates, not both zero when the extension is quadratic (otherwise use the identity). The maximum increases by at most $(2\sqrt2)^j$, since $u_n$ is fixed. Reverse the fields. No return to a prescribed line is implied.

**Improvement for odd $\nu$.** Continuing (2) for two more quadratics gives the same normalized dyadic different $n+2-1/m$ on $K_{n+2}$ as on $L_n$. At every prime of $C$, the two extended absolute differents therefore agree: at odd primes by the unramified comparison, at two by total ramification and the computation. The extended $I_j$ coincide. Now take the two ordinary traces **without** any clearing, so

$$ (2\sqrt2)^{-1}\le\lambda_j(L_n)/\lambda_j(K_{n+2})\le2\sqrt2\quad(j\ge1).\tag{3}$$

This is a total factor, not its $j$th root. At the split second lift the fourth-power generator below actually belongs to the common $E$ and gives equality at multiples of four by the same product-formula lower bound. Omitting the clearing indiscriminately is false; see §6.

## 2. A single direction paying the two later marks

For $2\le n\le4$ use

$$ g_n=\frac{t d_{n-1}}{u_n}\prod_{i=2}^{n-1}\frac{d_{i-1}}{u_i^2},\qquad
 W_d(k)=1-\gcd(d,k)/d,\quad H_d(k)=k/d+W_d(k),\quad R_d(k)=k(1-1/d)-W_d(k).$$

Here $W_1=R_1=0$. Use the direction $g_n^m\mathbb Q$, **not** its extension by arbitrary scalars from a larger field. At an odd prime subtract the coordinate denominator $\max(0,-v(u_n))$ from $v(g_n)$. The price sheet lists this corrected order and the available normalized different:

|location, $k$ the indicated order|corrected order|different|
|---|---:|---:|
|$q^k\parallel a^4-b^4$|$k/m$|$W_m(k)$|
|$q^k\parallel a$|$4k/m$|$W_m(4k)$|
|$q^k\parallel b$|$8k/m-4k$|$W_m(8k)$|
|first half-mark $d_j$, $v(u_{j+1})=+k$, $j\le n-2$|$-k(1-1/Q)$|$W_Q(k)$|
|same, $v(u_{j+1})=-k$|$-k(1-2/Q)$|$W_{Q/2}(k)$|
|remaining places including the final half-mark|0|0|

Here $Q=2^{n-j-1}$. **Proof.** Odd contacts with zero or one give a zero of half the order at the next step; poles give a zero of unchanged order. At a first half-mark the reciprocal roots have orders $\pm k$ by the Newton polygon; the next parameter hits one or infinity to order $4k$. Thus the terminal $t$ has orders $k/Q,2k/Q$. The factor $d_j/u_{j+1}^2$ contributes $-k,3k$; the next $d$ contributes $0,-4k$. No later nonunit occurs. At the final half-mark the pole of $t$ on the negative sign leaves exactly the coordinate denominator after multiplying by $d_{n-1}/u_n$. At a pole from $b$, $d_1$ contributes $-4k$. These calculations give the entire middle column. Unit roots require at most unramified extensions at odd primes, so the value-group denominators of the successive roots, including the last, give exactly the indicated tame indices. Full degree from §1 ensures all conjugates occur: the two $F$ signs have weight $1/2$ each; the two $G$ signs weight $1/4$ each with the other half unaffected.

**Explicit integral formula.** Put $X_n=g_n^m$ times the rational scalar below, all products odd and over exact valuations. Write $\delta=(n+2)m-1$ if $\nu$ odd, $0$ otherwise. Use the $F$ product only for $n\ge3$ and $G$ only for $n=4$:

$$
2^{-(3m/2+\nu-6)-\delta}\,b^{4m}
\prod_{(A,e)=(|a^4-b^4|,1),(a,4),(b,8)}\ \prod_{q^k\parallel A}q^{-mH_m(ek)}
\prod_{q^k\parallel F}q^{m\max(R_{2^{n-2}}(k),R_{2^{n-3}}(k))}
\prod_{q^k\parallel G}q^{m\lfloor k/2\rfloor}. \tag{4}$$

This lies in $I_m$. The numerator at a half-mark must cover the **maximum** local shortfall, not the average. On $G$, $R_2(k)=\lfloor k/2\rfloor$. At two $m v_2(g_n)=3m/2+\nu-6$; for even $\nu$ we deliberately spend no dyadic different. All exponents are integral. For odd $\nu$ this scalar generates the full rational intersection by the local equalities on at least one branch per prime. In fact its square root is rational: $ek$ and $(m,ek)$ have the same parity, the half-mark exponents are even, and the two dyadic terms have even sum. Thus the same calculation works at $m/2$ too. This does not make every rational intersection an unrestricted minimum.

At depth three the residual **odd** ideal norm is $T(F)^{m^2/2}$ where $T(h)=\prod q^{\lfloor v_q(h)/2\rfloor}$, since the positive $F$ side is tight and the other side is overpaid. At depth four a $G$ factor contributes $q^{(3m^2/4)\lfloor k/2\rfloor}$ to this index. On $F$ use the larger minus the mean of the two $R$'s, times $m^2$ in the exponent. In particular (4) has zero odd residual when both later marks are squarefree. This computation locates what an unrestricted change of direction could save.

## 3. $B=r^8$: exact minimum and an unbounded tensor-order gap

At depth two write $a=N,b=D$ (either order of $B\mp4$), $P=\prod_{q^k\parallel Bc}q^{W_8(k)}$, $T_0=\operatorname{sf}(N)=N/T(N)^2$. The *split formula* *(private archive)* is correct with the corrected sign. More sharply,

$$Y=\frac{(t d_1/u_2)^4D^{12}}{2^{21}
\prod_{q^k\parallel Bc}q^{(k+8-(8,k))/2}
\prod_{q^k\parallel N}q^{(4k+8-(8,4k))/2}},\qquad (Y)=I_4,\quad Y^2=X_2.$$

Here $(d,k)$ means gcd. There are no active half-marks at depth two in (4). Every finite order is tight. For $H=|d_1|\max(|u_2|,|u_2|^{-1})$ all eight weighted sizes coincide: changing the fourth root changes no absolute value, and taking the reciprocal of $u_2$ divides $|t|$ by $|u_2|$. Equivalently $H=1+\sqrt{1-d_1^2}$ for $0<z_1<1$, $H=|d_1|$ for $z_1<0$. Using $|t|^4=8|u_2|^2\sqrt{|z_1(1-z_1)|}/|d_1|^2$ gives

$$ \boxed{\lambda_{4j}^{1/(4j)}=\|Y\|_4^{1/4}=2^{-31/8}D^2\sqrt H/(P\sqrt{T_0})\qquad(j\ge1).} \tag{5}$$

Indeed the product-formula lower bound is attained. This is also the rational-direction minimum since $u_1\in\mathbb Q$ and the extra $u_1^{-2}$ in the [lab direction](../persistent/astra63_phase2_unified_lab/FINAL_REPORT.md#L132-L154) is rational. $Y$ belongs to $K_3$ because $t^4\in K_2$.

**Before versus after.** The power-one line generator is $g_2D^3/(2^5\prod_{Bc} q^{\lceil k/8\rceil}\prod_N q^{\lceil k/2\rceil})$ by flooring $H_8(k),H_8(4k)$ and $42/8$. The eighth power divided by $X_2$ is exactly

$$4\prod_{q^k\parallel Bc,\ l=k\bmod8\ne0}q^{l-(8,k)}.\tag{6}$$

The factor 4 is dyadic; $N$ has no rounding loss. Thus on $B=r^8$ the odd gain is **only** on $c$ and is absent for all local residues $0,1,2,4$. A cubic contact already forces a genuine denominator four in the per-power rational allowance (e.g. $r=821,q=17$). Four is therefore minimal for uniform attainment **within this line**, not a claim about arbitrary directions at powers one and two.

**An infinite positive-fraction separation on the requested family.** There are unbounded odd prime divisors $q$ of values of $f(r)=r^{16}+16$: if the primes were confined to a finite set, take $r$ a large multiple of 16 and all those primes; $f(r)/16>1$ is one modulo each. Each odd root is simple. Lift to $q^7$ and among the at most six successive translates from its least residue choose odd $q^7\le r<6q^7$ of exact order seven (one forbidden digit modulo $q$; discard small $q$). Equation (6) saves at least $q^{3/4}$ per power, i.e. $(3/448)\log c-O(1)$ logarithmically. This is a countersequence to **bounded tensor-order loss**, not to the target inequality. At $q=17$ one such $r$ is $1065871033$.

This separation need not rely on picking a single translate. On the unbounded sequence of intervals $X=q^8$, the one lifted class modulo $q^7$ already gives at least $(q-3)/2$ odd inputs in $[X,2X)$ of exact order seven (discard at most one lift modulo $q^8$). They save at least $(3/512)\log c-O(1)$ per power in logarithms. This lower count asserts neither a positive density nor a gain on every dyadic interval.

### 3.1 Where a genuine exceptional sequence must live

Put $L_8(h)=\sum_{q^k\parallel h}(7k/8-W_8(k))\log q$. For all $k$ the coefficient is between $\lfloor k/2\rfloor$ and $7\lfloor k/2\rfloor/4$, and at most $k-1$, by checking parity and $\gcd(8,k)$. For $B=r^8$, $r\ge3$ odd, the exact left side of the requested estimate satisfies

$$\log(P\sqrt{\max\operatorname{sf}(B\pm4)})=18\log r-L_8(c)-\min_\pm\log T(B\pm4)+O(1).\tag{7}$$

So the all-slack target is an upper bound $(2+o(1))\log r$ on **these two losses together**. In particular $T(c)^{7/4}\min T(B\pm4)\le r^{2-\tau}$ gives a strictly negative linear margin for some branch. If $T(c)\ge r^{2+\tau}$ both branches fail even with a small positive slack. When the two quartic pairs have subpower square part, $T(c)\le r^{8/7-\tau}$ suffices. The exact obstruction is the weighted loss, not just the size of $T(c)$.

**One simpler radical test.** The three odd factors of $r^{32}-256=c(B-4)(B+4)$ are pairwise coprime. Hence the loss in (7) is at most $\log((r^{32}-256)/\operatorname{rad}(r^{32}-256))$. Already $\operatorname{rad}(r^{32}-256)\gg_\epsilon r^{30-\epsilon}$ suffices. A countersequence with loss $>(2+\tau)\log r$ would give primitive triples $256+(r^{32}-256)=r^{32}$ of asymptotic quality at least $32/(31-\tau)$ (limit inferior, for $0<\tau<1$). This is a reduction, not an appeal to abc as evidence.

**Unconditional contrast, not a change of sampling measure.** For all odd $B\in[X,2X)$ outside $O_{\theta,\epsilon}(X^{1-\theta+\epsilon})$, $0<\theta<1/4$, **both** minima in (5) are $\ll X^{-9/8+(9/2)\theta}$. Apply the square-part argument of [round one](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L304-L308) to $B,B\pm4,B^2+16$. Through square roots $T\le X^{2/3}$ sum $O_\epsilon(T^\epsilon(X/T^2+1))$ for $T>X^\theta$ by simple odd roots. Beyond that only the quadratic matters: $B^2-sT^2=-16$, $s\ll X^{2/3}$ squarefree. For fixed nonsquare $s$, the element $B+T\sqrt s$ generates an ideal dividing $(16)$ with boundedly many choices. Positive generators of fixed norm for a fixed ideal differ by units of norm one separated by integral trace, giving $O(1)$ in this dyadic range. Factor directly for $s=1$. Now use $L_8(B)+L_8(c)\le(7/2)\theta\log X$ and $T(B\pm4)\le X^\theta$. This estimate on $B$ **cannot** be restricted to $B=r^8$ by density.

## 4. Prime starts: actual support, and what is left in degree 16

Use $p\in[X,2X)$ odd prime. Signs $+,-$ now label the **first** choice $p,1/p$; the later local signs occur inside each field. Write $U=\operatorname{sf}(\operatorname{odd}(p^4-1))$ and $S(h)=\prod_{q\parallel h}q$ (only order one). For $F_+,F_-$ one gets $2p^4-1,p^4-2$. The $G_+$ polynomial has coefficients $16,-32,152,-136,1$ in descending powers of $p^4$, and $G_-$ the reverse. Both are irreducible over $\mathbb Q$ with absolute discriminant $2^{184}3^{16}$ [computed by exact polynomial arithmetic]. In [round one's test](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L396-L401) the two bracket quantities are therefore exactly $\log(S(F_+)S(F_-))$ and $\log(S(G_+)S(G_-))$. In particular, the coefficient of the second is not to be doubled again.

### 4.1 Exact thresholds, full versus simple

Let $j=0,1$ denote $+,-$ respectively. With $C=\operatorname{odd}(p^4-1)$ write $A_j=\exp(32D^o_{L_4})$. By §2,

$$\begin{aligned}
 A_j&=p^{28-4j}\prod_{q^k\parallel C}q^{32-(32,k)}
 \prod_{q^k\parallel F}q^{32-4(4,k)-8(2,k)}\operatorname{sf}(G)^4,\\
 A_j&\ge A'_j=p^{28-4j} U^{31}S(F)^{20}S(G)^4.\tag{8}
\end{aligned}$$

The weight of $G$ in the full test is the **odd-exponent** kernel, not the simple kernel. The upper bound on the height cost can also be sharpened without any conjecture:

$$ \log\lambda_{32}/32\le\log(35p^8)-\log A_j/32+(3/64)\log p.\tag{9}$$

To see the constant, at depth two the Mahler measures of the two primitive reciprocal quadratics are $2p^4-1$ and $p^4+2\sqrt{p^4-1}$, both $\le2p^4$. Apply twice $2h(u_{i+1})\le4h(u_i)+\log(1+\sqrt{10})$ from [round one](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L310); $16(1+\sqrt{10})^3<35^2$. For the smaller discriminant cost descend the final gamma line $\gamma=(t d_3/u_4)^{32}$ to $K_3$, as in the [weighted descent](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L68-L76). Here the dyadic rounding can be omitted: above 2 the valuation of $\gamma$ in base units is a whole number by §2. Cancel it, include the powered **base** codifferent there and ignore the final relative dyadic different. At each odd base place $v$, the order of $(t d_3/u_4)^4$ minus the fourfold coordinate cost plus four relative differents, divided by relative index, is $(k+8-(8,k))/2$ on a zero or one, $-3k+4-(4,k)$ at a pole, zero otherwise, by the same one-step factorization. These are integers independent of prolongation. Hence multipliers on $K_3$ can prescribe equality of all odd orders, using a fractional **ideal**, not asserting principality. The absolute archimedean weights agree above each embedding by reciprocity. Minkowski on intervals and complex discs for that ideal, with the usual covolume $2^{-r_2}\sqrt{|\Delta_{K_3}|}$ times its norm, gives the log upper bound $h-D^o_{L_4}-D_{K_3,2}+D_{K_3}/64$ (the complex constant is nonpositive). Only $C$ ramifies oddly in $K_3$, with indices dividing four: $p$ has orders $4,2,1$ or $4,4,2$ and the later marks are still unramified there. Thus $D^o_{K_3}\le(3/4)\log C\le3\log p$. This proves (9), including the finite intercept. Conversely every power costs at least $8\log p-\log A_j/32-O(1)$ by bounded dyadic degree and height functoriality.

**Consequences.** On any sequence with $\log U=(4+o(1))\log p$ and $\log S(F)=(4+o(1))\log p$, let $t_G=\log T(G)/\log p$. Then

$$ \frac{h-D_{L_4}}{\log p}= -\frac54+\frac j8+\frac{t_G}4+o(1).\tag{10}$$

The exact sign change for the product-formula obstruction is $t_G=5-j/2$. A fixed margin **above** it forces positive linear cost at every power. A fixed margin **below** it guarantees negative linear cost at some sufficiently large fixed power by ordinary Minkowski ($D_{L_4}=O(\log p)$). For power 32 itself the following tests suffice with a fixed positive margin:

|test|$p$ branch|$1/p$ branch|
|---|---:|---:|
|lower bound on $\log S(G)/\log p$ using (9)|$>51/8$|$>59/8$|
|upper bound on $t_G$ using (9)|$<77/16$|$<69/16$|
|upper bound on $t_G$ for the **specific rational direction** (4)|$<5/4$|$<9/8$|

For the last row, the $F$ correction in (4) is $p^{o(1)}$ under the stated hypothesis. The $G$ term in the log cost is $-\log G/8+\log T(G)$ by §2, not $-\log\operatorname{sf}(G)/8$. The archimedean maximum-minus-mean term for $g_n$ is $O_n(1)$ here and for $B\to\infty$: the second roots tend to $\pm i$ or $-1$ for prime starts and to 1 for $B$; subsequent roots tend to 1. Thus all $u_i$ for $i\ge2$ stay bounded above and away from zero, as do $d_i$ for $i\ge2$. The identity for $|z_{i+1}|$ in §1.1 gives bounded ratios of the nonzero $|t|$ over all embeddings by induction from rational $z_1$. This proves the comparison without cancelling the size of a single preferred embedding. The last thresholds also mark failure with a fixed margin in the other direction **on that rational line**: the neglected dyadic different in the even-$\nu$ case is bounded.

### 4.2 What is unconditional on prime arguments

The first two depths admit **explicit** versions of the signed theorem. Keep (4) at depth two. At depth three omit the $F$ correction there and multiply instead by $(b^4d_1u_2)^{m/4}$. At the positive $F$ sign this adds $k/2$ per power, at the negative sign zero; at primes of $b$ the rational factor cancels the pole. Hence no $F$ different is used; the residual there is exactly that unspent different, with no further overpayment. All archimedean ratios remain bounded. The resulting upper bound is $2^{n-1}\log p-(1-1/m)\log U-W_m(4\cdot2^j)\log p+O(1)$ for $n=2,3$. Taking $\theta=1/64$ in the [elementary Pell count](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L304-L308), $U\gg X^{125/32}$ outside $O_\epsilon(X^{63/64+\epsilon})$ inputs. Even on the worse branch the bounds are respectively **$-363/256$ and $-83/512$ times $\log X+O(1)$** (additive bounded error). This removes the Minkowski tax at those depths, with no quartic theorem input.

**Elementary large-square filter at the two later marks and on $c$.** For any of the fixed separable polynomials here, any $0<\rho<1/4$ and $0<\theta<1/4$, the part of $T(f(n))$ supported at primes $q\le X^{1-\rho}$ is $\le X^\theta$ outside $O_{f,\rho,\theta,\epsilon}(X^{1-\min(\rho,\theta)+\epsilon})$ integer inputs $X<n\le2X$. Indeed exclude first $X^\theta<q\le X^{1-\rho}$ with $q^2\mid f(n)$ by summing the root-class bound. If all remaining primes are smaller, a first partial product of the square root crossing $X^\theta$ is $\le X^{2\theta}$. Sum $O_{f,\epsilon}(D^\epsilon(X/D^2+1))$ over that interval. The root counts used are uniform by simple lifting off the discriminant and bounded root multiplicities at the finitely many bad primes: for sufficiently deep solutions Bézout with $f'$ bounds the derivative order; in each class modulo one more than that bound, subtraction forces two solutions modulo $q^k$ congruent modulo $q^{k-O_f(1)}$. For $k\ge2$, $k\le3\lfloor k/2\rfloor$, so this also controls the lost simple mass. This proof covers prime arguments with the same exception count.

**A second unconditional cut, at the opposite end.** For each fixed separable $f$ here of degree $d\ge3$, the set with $T(|f(n)|)>X^{(d-1)/2+\rho}$ has size $O_{f,\rho,\epsilon}(X^{1-2\rho+\epsilon})$. For $c$ and $G_+$ a direct Pell proof works: $c=(r^8)^2+16$, $G_+=(4p^8-4p^4+17)^2-288$ for large $p$, and the squarefree multiplier is $\ll X^{1-2\rho}$. Use the same bounded ideal and trace argument as in §3.1.

Here is a uniform proof also covering $G_-$ and the quartics. For fixed squarefree $s$ with $f(n)=\pm s y^2$, take a fixed splitting field and three roots $\alpha_i$. Outside fixed bad places and primes over $s$, all $n-\alpha_i$ have even orders, by pairwise disjointness there. The possible squareclasses of each have cardinality $O_f(C_f^{\omega(s)})$: record parities at those places, then the kernel is bounded by the finite class-group 2-torsion and units modulo squares. For a fixed tuple adjoin the three square roots, getting a single field of uniformly bounded degree for all its inputs. Put $z_i^2=n-\alpha_i$. The elements $z_i-z_j$ are units **outside the fixed bad primes alone**, since their products with $z_i+z_j$ are fixed nonzero differences and both factors are integral there. The ratios $(z_1-z_2)/(z_1-z_3),(z_2-z_3)/(z_1-z_3)$ sum to one. By the bounded-rank unit equation theorem (Beukers–Schlickewei, *The equation x+y=1 in finitely generated groups*, Acta Arith. 78 (1996), Thm 1.1), there are boundedly many ratios independently of the field: the degree and the number of places above the fixed set bound the rank. The first ratio $R\ne0,1$ determines $t=z_1/(z_1-z_3)$ from $(2Rt-R^2)/(2t-1)=(\alpha_2-\alpha_1)/(\alpha_3-\alpha_1)$, a nonconstant fractional linear equation. Then $(z_1-z_3)^2$ and $n$ are determined. Summing $O_{f,\epsilon}(s^\epsilon)$ over $s\ll X^{1-2\rho}$ proves the cut. It stops at exponent $15/2$ for the degree-16 inputs, **not** the needed $77/16$ or $8/7$.

Applied separately to the four coprime-within-pair quartics in §4.3 and to $c$, the cut gives a weak but unconditional bound **on the thin family itself**: for $0<\rho<1/4$ outside $O_{\rho,\epsilon}(X^{1-2\rho+\epsilon})$ odd $r\in*X,2X)$, each quartic and $c$ have squarefree kernel $\gg X^{1-2\rho}$. Thus for both choices $P\sqrt{\operatorname{sf}(B\pm4)}\gg X^{(15/8)(1-2\rho)}$ since $P\ge\operatorname{sf}(c)^{7/8}$. The required exponent is near **16**, not $15/8$.

### 4.3 A separate literature-dependent gain for the quartic terms

I isolate the external analytic input to avoid treating a new manuscript as an independently checked theorem. Let **Q4** be the degree-four case of *Squarefree values of quartics and power-free values of polynomials*, 24 September 2026, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`, `build/sections/01-introduction.tex` lines 197–214, proposition `prop:large-prime-tail`: for fixed primitive irreducible positive-leading quartic $f$, the number of $X<n\le2X$ with some prime $q>X$, $q^2\mid f(n)$ is $O_f(X^{1-\delta_f})$ for some $\delta_f>0$. No local admissibility is required. I inspected the statement, sieve, enlarged parameter cell and scope of the argument, not the complete determinant proof. The following implications use Q4 explicitly; the preceding results do not.

**Prime-window transfer using only Q4.** A naive $O(\pi(X))$ rounding error does not suffice for prime arguments. Fix any integer $H\ge2$ *before* taking the limit. Split inputs as $n=Hm+a$ for $0\le a<H$. Apply Q4 to the signed primitive part of each fixed $f(Hm+a)$ with parameter $X/H$ (at most two endpoint changes per class; content primes eventually absent). This treats all $q>X/H$ with $o_{f,H}(X/\log X)$ exceptions. For $X^\theta<q\le X/H$ sum the root counts: $O_f(X^{1-\theta}+\pi(X/H))$. Below $X^\theta$ use the partial-product proof above. Divide by $X/\log X$, take the limsup, then let $H\to\infty$. Thus for every fixed $\theta>0$ the exceptions to $T(f(n))\le X^\theta$ are $o_f(X/\log X)$, strong enough for prime inputs. No uniformity in translated polynomial coefficients is used. This argument alone gives no fixed power saving. The verifier also checks the rational margins of the manuscript's enlarged first quartic cell (`12-certificate.tex`, `13-cyclotomic.tex`); no extension of that specialized proposition is needed here.

Apply this to $2x^4-1,x^4-2$ and the four factors $x^4\pm2,x^4\pm2x^2+2$ (Eisenstein at two, reversing for $2x^4-1$). Factors in each pair have coprime odd values: use the difference $4$ or $4x^2$ and oddness. These are exactly the two products $r^8-4,r^8+4$. Thus Q4 puts **both** split square parts at $r^{o(1)}$ and **both** prime-start first simple masses at $p^{4-o(1)}$ in density, in the sense of any fixed tolerance. For example, (4) at depth three then costs at most $(-3/2+o(1))\log p$ and $(-5/4+o(1))\log p$ respectively in density. Q4 does not treat $r^{16}+16$ or either $G$. The exact weighted degree-16 tail in (7) and the two separate thresholds in (10) are the unresolved step even granting Q4.

## 5. Hostile audit of support, counting and first-order index claims

### 5.1 Which sections really pay?

For the original support family call the summands $A,B_0$, total $c$, $H=\log c$, $C_n=2^{n-2}$. With $z_0=-A/B_0$, the two odd denominators of the tame index are $2^{n+2}$ on $Ac$ and $2^{n+1}$ on $B_0$ before gcd reduction. The zero/one and pole calculations in §2 prove this even when the global degree drops. The product formula in §1, $h(u_n)=C_n H+O_n(1)$ and bounded dyadic degree give [SUPPORT (1)–(2)* *(private archive)* for any power, without optimizing a line. On $A=16,B_0=s^{2^{N_0+2}}$, $2\le n\le N_0$, the $B_0$ charge is zero in every orientation; $c$ gives at most $(1-2^{-n-2})H$, less at a pole. Thus the stated outside budget follows. To derive the *individual sign test* *(private archive)*, the first nonunit $u_i$ has integral absolute order $k$ and gives denominators $q_+=2^{n-i},q_-=q_+/2$ for $i<n$. Bound each charge by $k(1-1/q_\pm)$ and the sum of zero or pole orders by $h(u_i)$. The summed coefficients are $C_n-1+2^{-n}$. Subtracting all other caps forces the advertised individual minimum. For $k\ge2$ the charge is at most $k(1-1/q_\pm)/2$, giving the simple-hit refinement too. These are necessary bounds, not constructions.

* **Split $B=r^8$:** at depth two $P\le c^{7/8}$, hence **$1/8-\delta$**, stronger than $1/16-\delta$, is forced outside $2B c$ in units of $H$, up to bounded error, under log cost $\le\delta h+O(1)$. Formula (5) spends exactly $\frac12\log\operatorname{sf}(a)$ there. At depth three the $c$ charge is $\le15H/16$, the $B$ charge $\le(\log r)/2\le H/32$ even when $r$ is not a square. Thus the pole of $u_1$ must supply at least $(5/32-2\delta)H-O_\delta(1)$, improving to $(3/16-2\delta)H-O_\delta(1)$ when $r$ is a square. Formula (4) spends $\sum_{q^k\parallel a}W_4(k)\log q$, $\frac12\log\operatorname{sf}(b)$ and $\frac14\log\operatorname{sf}(F)$ on the two initial signs and the next zero sign, respectively. Do not simply apply the $N_0=3$ premise to $r^{16}$.
* **Prime starts are different triples:** $z_0=M(p)$ has primitive summands $((p-1)/2)^2,((p+1)/2)^2$ and total $(p^2+1)/2$. Its old primes can pay much more. Outside their doubled support the **first** sign of (4) pays $W_m(4)\log p$ or $W_m(8)\log p$: respectively $(1/2,0),(3/4,1/2),(7/8,3/4)$ at depths 2,3,4. In particular the $1/p$ branch really pays **zero** outside at depth two. The depth-three modified direction in §4.2 uses nothing else. At depth four (4) additionally spends the $F$ positive sign $\frac12\sum W_4(k)\log q$, its negative sign $\frac14\log S(F)$, and the $G$ positive sign $\frac18\log\operatorname{sf}(G)$. These follow by taking the positive part **after** the maximum correction in (4); at $F$ the negative sign pays nothing for $k\ge2$. The lost residual in the product formula can be positive even when all active odd-exponent places at a level pay. No contradiction with the support theorem.

### 5.2 Counts and the nonsplit line

For $z_0=-A/B_0$, $B_0$ odd, write $N=A+c$, $U_N=T(N)$, $q=v_2(Ac)$. Independently checking the *explicit Brox section* *(private archive)*: for $D=(td_1/u_2)u_1^{-2}$, $D^8=\Theta$, $N^2D$ has coordinate-corrected orders $k/16,k/8$ on $Ac,B_0$ and $k/2,k$ on the two $N$ signs. The first two use $v(z_1)=k/2,k$, the last two the pole/one calculation of §2 and $v(u_1)=\pm k$. The dyadic order is $9/8+q/16$ by the reciprocal identities. Therefore

$$ x'=\Theta\,2^{-9-\lfloor q/2\rfloor}N^8U_N^8
\prod_{p^k\parallel Ac,\ p>2}p^{-8H_{16}(k)}
\prod_{p^k\parallel B_0}p^{-8H_8(k)}$$

is integral in $I_8$ and uses the maximal odd rational denominators. On $N$ the two residual orders are $0,8\lfloor k/2\rfloor$. Multiplying by $(u_1N)^2/U_N^8$ recovers $x$ with residuals $4[k\text{ odd}],0$. In particular, *BROX line 62* *(private archive)* has the **wrong spend gloss**: the positive residual is **unspent** different, not payment. The element $x'$ actually spends it. This agrees with *SUPPORT 37–49* *(private archive)*; the formula and counting estimates for $x$ are unaffected. Since $|u_1|=1$ the norm ratio per power is $U_N/N^{1/4}$. The lab's specified power-one choice divided after eighth powering by $x'$ has dyadic factor $2^{1+\lfloor(q\bmod16)/2\rfloor}$ and odd factors $p^{8(l-(k,d))/d}$ for $l=k\bmod d\ne0$, $d=16,8$ on $Ac,B_0$; on $N$ use $16k-8\lceil k/2\rceil=8k+8\lfloor k/2\rfloor$. This verifies *TRANSFER 60–82* *(private archive)*, including the $p^{3/4}$ example, without treating that dyadic choice as optimal. The *MARKED table* *(private archive)* is a distinct intersection: $\lceil m(3k/4-W_4(k))\rceil=m\lfloor3k/4\rfloor-\lfloor m/2\rfloor[k\equiv3\bmod4]$ by residues. In particular the square gap at $S=1+p^3$ is at least $(\log p)/2-O(1)$, consistent with (6), not the same lattice.

For clarity, $|z_1|=8B_0\sqrt{Ac}/N^2$, $|1-z_1|=1$ and $|d_1|\max(|u_2|,|u_2|^{-1})\le 1+2\sqrt2$ since $|z_1|\le2$. Substitution gives $\|x\|_8^{1/8}\le 2^{1+1/16}\sqrt{1+2\sqrt2}\,c/P<5c/P$ for **this** orientation's old odd $P$. Exactly one summand or total is even, with missing weight $\ge1/2$. Thus with $w_d(p^k)=p^{-W_d(k)}$ the bound is $10c\,w_{16}(A)w_8(B_0)w_{16}(c)$.

1. Write $h=s^d v$ with $v$ free of $d$th powers. Then $\sum_{h\le X}w_d(h)\ll X^{1/d}(1+\log X)^{\log_2 d}$ for $d=8,16$: the $v$-exponents $k<d$ dividing $d$ give $1/p$, a colored squarefree sum bounded by $\sum_{t\le X}\tau_{\log_2d}(t)/t$; other exponents cost an absolutely convergent product since $k-(k,d)\ge2$. This step must precede discarding size cutoffs.
2. Each pair of coordinates determines the third. Hölder on the three pair-products bounds the sum of the weight product to power $2/3$ by $(S_{16}^2 S_8)^{2/3}$ with $S_d$ the preceding sum. The exponents are $1/6,22/3$ on $X,1+\log X$. The threshold $e^M c^{-\theta}$ costs at most $10^{2/3}e^{-2M/3}X^{2(1+\theta)/3}$ for $\theta\ge-1$. This proves *the claimed total estimate* *(private archive)* with an absolute constant, in particular $11/12$ at $\theta=1/8$.
3. At fixed $c$, instead take power $1/2$ and Cauchy–Schwarz in $B_0$. The variable part contributes $c^{3/32}(1+\log c)^{7/2}$ and the threshold contributes $O(e^{-M/2}c^{(1+\theta)/2}\sqrt{w_{16}(c)})$. This gives $21/32$ at $\theta=1/8$. Squarefree $c$ saves $15/32$, and squarefree $N$ with $x'$ saves another $1/8$, giving **$1/16$** as *claimed* *(private archive)*. These are upper bounds, not counts of failures of an optimum. No hidden degree or exponent loss found.

### 5.3 Collision versus the first-order class

*November 13–28* *(private archive)* is correct over a DVR. For $S=Z\cap\operatorname{im} T_K$ and $P=c+XQ$ annihilating the image, $cs=-TQ(T)s$ gives $cS\subset T(Z)$. As $S$ is saturated, reduction injects into $Z/\pi Z$. In Smith coordinates the positive exponents $a_i$ number exactly the residual rank loss $d$ and satisfy $1\le a_i\le v(c)$. On the residual kernel, $x\mapsto Tx/\pi\pmod{T(Z)+\pi S}$ is well-defined and has image exactly the summands $a_i=1$. Thus a nonzero class and $d=1$ give length one; rank loss alone fails for the triangular matrix with diagonal $\ell,2\ell$ and upper entry 1, length two at odd $\ell$. No identification with an archive index is implicit.

For *COLLISION 7–42* *(private archive)*, use jet size $s$ to distinguish the family parameter. The block on the two colliding sections has entries $\binom{s}{i-j}\delta^{s-i+j}$, $h=v(\delta)>0$. For row/column lists $I,J$ in increasing order, a nonzero $k$-minor has $i_a\ge j_a$. Reverse both and subtract $(k-1,\ldots,0)$ to get conjugate partitions $\lambda',\mu'$. All terms have the same $\delta$-power $ks-|\lambda|+|\mu|$; the remaining determinant is dual Jacobi–Trudi for $s_{\lambda/\mu}(1^s)$. Littlewood–Richardson expands into straight shapes of the same weight contained in $\lambda$ (symmetry of the two lower indices), so valuations cannot beat the best such straight shape. Each straight shape inside $(k^{s-k})$ occurs for the first $k$ columns. This proves the minimum, not just its lower bound. Writing $B'=\{\nu_i+s-i\}$ encodes exactly the $s$-subsets of $[0,s+k-1]$ containing $0,\dots,k-1$. The Weyl dimension formula adds $v(p)\sum_{x<y\in B'}v_p(y-x)$ less the constant denominator. Grouping by residue modulo successive prime powers charges $v(p)\binom t2$ for $t$ selected in each node. Min-plus convolution on counts is exact; marginal lists stay sorted because the node increment is increasing, justifying the faster merge. An equal-characteristic positive valuation of the integer dimension is excluded by penalty $ksh+1$ **after** denominator subtraction. The general-DVR shortcut $d_1=h+v(s)$ is false, already $s=2$, $\pi=\sqrt2$, $h=1$ gives $2$ rather than $3$.

**A compulsory-branch failure, not just a matrix example.** Every entry is in $(\pi)$; rank loss is $s$, total length $s^2h$. After dividing the matrix by $\pi$, at most the bottom-left entry survives, precisely for $h=1$ and residue characteristic not dividing $s$. For $s>1$ that nonzero class does not imply length one. For $s=1$ it succeeds exactly on simple hits. On the original four-point lattice at $a/c=16/c$ all primes of $B\pm4$ are away from $2Bc$; **there is no collision block at all** there. Even adding the half-mark yields $h=k$, since $1-2z_0=(B-4)(B+4)/c$. Take $B=13^{16}$ and choose $u_1=(B+4)/(B-4)$. Then $3^3\parallel B-4$ and the compulsory depth-three pole sign has index two, different length one upstairs, but the first-order class of the added collision vanishes for **every** $s$. Reversing orientation at $B=47^{16}$ gives the corresponding pole at $5^3\parallel B+4$. Exact orders persist on their odd residue classes modulo $2\cdot3^4$ and $2\cdot5^4$. Even a simple contact becomes order two after ramified base extension of that block. In the normalized tame local model, by contrast, after removing the unramified part one has a uniformizer square root of a unit times the base uniformizer, and multiplication by its derivative $2\pi_L$ over $\mathcal O_L$ has length one and nonzero first-order class. This is why the unreplaced jet block cannot be that normalization. The sign is compulsory **in aggregate**, not a claim that every section must spend at this particular prime.

### 5.4 Verdicts on the handoff

|claim at `48342cf`|verdict and exact scope|
|---|---|
|TRANSFER: compatible fields and trace (§1.2)|**Verified**, including degree drops and wild 2. Improved to a constant total factor on the odd-$\nu$ slice only. Neither the new mark nor an arbitrary fixed direction transfers.|
|TRANSFER: power-one comparison (§5.2); MARKED square (§5.2)|**Verified** for the stated two elements and the stated lattice respectively. Not a dyadic optimality assertion for the nonsplit elements.|
|FIBRES; brox/UPDATE §1 (§5.2)|**Verified**, including the order of quantifiers, $11/12,21/32,1/16$ and log powers. Squarefree-filter count uses the better element and both squarefree conditions.|
|SUPPORT and dexter/UPDATE (§§1–3, 5.1)|**Verified** on nonstopped paths; the minus sign in the corrected eliminant is essential. The special family is not the S1b family. The spend description of the earlier BROX formula, not the later SUPPORT correction, needs the reversal in §5.2.|
|november/UPDATE; COLLISION (§5.3)|**Verified** as local algebra. **Refuted** as a direct identification of the raw four-point or added half-mark first-order class with the needed normalized payment. No comparison map to the archive determinant supplied.|

## 6. Finite independent replay

Run `python3 -Bu attacks/checks/astra63_w20_lane4_r2_exceptional_b_r8_depth4_and_48342cf_check.py --selftest` with Python 3.12 and PARI/GP 2.15.4. The designated remote run passed. The verifier uses no imported handoff scripts, floating-point log decisions, presumed squarefree cofactors or probable-prime substitutions.

* **Split.** All 256 odd $3\le r\le513$ and the deliberately added cubic hit 821, counted together: 16 nonsquarefree $c$, one odd rounding gain, 14 simultaneous nonsquarefree $B\pm4$. All 257 pass $P\sqrt{\max\operatorname{sf}}\ge c$; 191 even pass $\ge c^{9/8}$. In both orientations of all 257, (5) is strictly below one. These are finite statements; the extra hit is not a random draw. Eight exact order-seven lifts check §3.
* **Maximal orders.** Independent elimination of successive $z_i$ and recovery by polynomial gcds gave 23 field/ideal checks: both second lifts at $B=9,21,3^8,5^8,7^8,3^{16}$; both third lifts at $B=9,21,3^8,3^{16}$ and the reversed third lift at $25^8$; both fourth lifts at $p=7$. The two nonunit residuals are $7^{128}$ at depth three ($B=9,25^8$, reversed); all others have norm one. The dyadic sign, omitted clearing, excess division by 2 and fourth-power ideal were tested. At depth three all 14 orientations of the six listed $B$ plus $25^8$ pass the explicit norm test, including the two overpayments.
* **Prime grid.** First 256 odd primes, $3\le p\le1621$. Of the two orientations, 15 each have repeated $F$, one each repeated $G$. All 512 have $S(G)>p^8$ and 504 have $S(F)>p^3$. The zero-slack [round-one](astra63_w20_lane4_fixed_curve_s1b_kodaira_spencer_and_geom.md#L396-L401) comparison $(A'_0A'_1)^{63}>p^{32768}$ passes 186; that omits the intercept. With the **finite** intercept in (9), $(A'_j)^2>(35p^8)^{64}p^3$ passes 112 and 66, the full $A_j$ passes 144 and 72, both full tests pass 71. Failure of a sufficient bound is not a lower bound.

|depth|explicit (4) below one, $p$|$1/p$|both|at least one|
|---|---:|---:|---:|---:|
|2|254|250|250|254|
|3|247|242|241|248|
|4|232|226|223|235|

Here (4) is always tested, not the modified §4.2 element. Full degree gives $m$ weighted embeddings per orientation. The checker encloses them by complex discs with dyadic rational centers, outward norm bounds and both reciprocal choices; each final fourth root gives identical modulus. For an approximate square root $w$, one of the two roots is within $|z-w^2|/|w|$ since the farther one is at distance at least $|w|$. All resulting norm intervals have relative width below $2^{-70}$ and exclude one. Thus the table concerns actual **sections**, not conditional log budgets. At even $\nu$ the section forgoes the dyadic different; a failed section says nothing about the optimum. The inequality and split profiles are bound to digests in the verifier.

* **Transfer and counting.** For $(2,3,5)$ the four $K_i$ discriminants in absolute value are $40,2^{11}\cdot3^2\cdot5^3,2^{31}\cdot3^6\cdot5^7,2^{79}\cdot3^{14}\cdot5^{15}\cdot7^4$; the two earlier quartic-terminal discriminants match the last two. At 7 the index-two and index-one local degrees are 8 each, all integral $z_4$ orders one; at 13921 the degrees at orders $1,2,0$ are $4,4,8$. Separate two-way basis tests of both trace components at powers 1,3,8 for $p=3,5,7$ at depth 1 and $p=7$ at depth 2 cover 120 basis vectors. The cleared tests all pass; 14 component checks fail without clearing on unequal-different cases. All 6,596 factored scalar ratios through total 180 match. Among 3,400,543 admissible ordered inputs through total 4096 the two sufficient tests fail 11,128 and 4,427 times over 2,034 and 978 totals (maxima 297 and 148 at 4096). Restricting to squarefree $c,N$ and multiplying the first test's $P^{16}$ by $N^4$ leaves 119 failures over 105 totals, at most two in a slice. These are **not** violations of a height statement.
* **Local algebra.** 19,560 endomorphism checks, 48 strict upper bounds, 41 excluded trace-and-determinant-zero matrices. Direct kernel-class test whenever rank loss is one. Independent min-plus recurrence versus integer Smith forms: 6,039 determinantal divisors including the 5,850 baseline and added contact cases. The same eight corner misses at 3 occur; $d_{128}$ for $s=256,h=1$ at $2,3,5$ is $16512,16507,16385$. Sixteen additional mutation pairs, plus the in-field negative controls. None of these finite checks proves a counting asymptotic or an external analytic input.

## List A — residuals and next attack

* I have neither proved the uniform (7) bound nor produced a violating sequence. Even the density-one version for $r^8$ needs control of the degree-16 tail. The tensor-order separation is a different, proved statement. Do not read the $B$-average as an $r$-average.
* The depth-four all-prime-except-a-power-saving theorem is open here, as is the weaker density-one statement. Equations (8)–(10) isolate the remaining degree-16 gap even granting Q4. No proof of Q4 is claimed. A useful single next attack is to bound the count of $p$ with $G_+(p)=s y^2$, $s$ squarefree, $p^{77/16-\epsilon}\le y\le p^{15/2+\epsilon}$: exploit $(4p^8-4p^4+17)^2-sy^2=288$ **and** the polynomial constraint on its first coordinate. Merely counting packets for each $s$ reaches only the upper endpoint.
* No universal small-norm theorem, comparison to the archive wedge index, printed intercept, formal certification or universal anchor follows. **Gate C delta 0/6. Research leverage HIGH** for the all-depth dyadic transfer improvement, the unbounded tensor-order separation on the actual exceptional family and the signed, testable distinction between rational-line and unrestricted depth-four costs.

Digest convention: verifier literal. For either Markdown file zero only the report and inbox 64-hex slots in the block below before hashing UTF-8 with LF. The handback gives literal digests for all three.

```yaml
completion_record:
  proved: "For every odd dyadic-order rational start in section 1, exact terminal dyadic different and total twist transfer factor at most 2 sqrt(2) at every power. Fourth powers attain the split minimum; an infinite r^8 family has a positive log-height tensor-order gap. Explicit signed depth-2/3 prime bounds off O_e(X^(63/64+e)) exceptions; depth-4 thresholds and finite certificates."
  open_assumptions: "The degree-16 square-factor tails for r^16+16 and the two prime-start marks remain uncontrolled in the critical ranges. Q4 is isolated as an external input, not independently certified. No universal closure."
  refuted: "Bounded tensor-order loss even on B=r^8; raw collision first-order classes as a model of every normalized compulsory-sign payment; the original nonsplit spend gloss."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — exact wild transfer improvement and a positive-height separation of integral images on the exceptional family."
  audit_needed: "Review the dyadic bases and twist in section 1, branchwise correction and conjugate bounds in sections 2–4, and the distinct local images in section 5."
  next_attack: "Count prime p with (4p^8-4p^4+17)^2-s y^2=288, s squarefree, y between p^(77/16-e) and p^(15/2+e), retaining the polynomial constraint."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_lane4_r2_exceptional_b_r8_depth4_and_48342cf_audit.md b435b94a044a474565e5cc617018d11d541ac3a49590c3eb63b9d82aab85b3eb"
    verifier: "attacks/checks/astra63_w20_lane4_r2_exceptional_b_r8_depth4_and_48342cf_check.py 0d50e726d2c93d9dc3079faa6787a8c32dfbcb8c7e159c31cb34348d987113ee"
    inbox: "wiki/inbox/20261212-185500_astra63-w20_lane4-r2-b-r8-depth4-48342cf_666c.md d4818f17687576f017419bb55b5e1acbdf26f5f6194af7e4d794fcc320c1496f"
```
