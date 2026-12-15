# Row 02 · Interpolation on the actual simulation labels

**Result.** The rational intercept remains open. On a hypothetical failure I get a dual relation on the actual integer arrays. For all sufficiently large residue primes it rules out even triple-dependent first-slot decoders of the stated degree, and some decoders using higher slots. There is a common normalized decoder in one visible coordinate at a higher degree. A second construction meets the degree budget with higher slots on a large **finite** set of primes fixed before lifting. The order of these quantifiers matters.

**Scope.** Base `519e085614c0e728bd1a360860ed3ba0fe4126b1`. One lineage, `unchecked`. Paper arguments, `exec: false`. The separate finite control is marked `exec: true`. Gate C +0/6 anchors, +0/41 files. Gate D +0/6 anchors, +0/41 files. All Tier-2 material stays CONDITIONAL-PREPRINT with zero credit. No premise about the validity of the checkpoint proofs or any audit is used.

**Sources.** RA denotes `statements_only/statements_only/AbcInequalityRationals.lean`, EA denotes `trusted_imports/openai_math_0a7d702b/ComparatorChallenges/EffectiveABC.lean`. The latter matches `trusted_imports/MANIFEST.json:129–132`, SHA-256 `6a2d2b454bceeb687029a981fb7bbbaa9acbdcc2249794799e371364b87cdc87`. The two interfaces display `sorry`. EA invocations below are explicitly imported statements.
[trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | OAI.NumberTheory.ABC.Effective.log_radical_bound]
[trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | OAI.NumberTheory.ABC.Effective.optimal_multiplier]

OBS denotes `attacks/wave-23/astra63_w23_w1_obs_w1_price_escape_cp188.md`, especially 17–30, 88–116, 128–138, 196–200. CP numbers refer to `attacks/persistent/astra63_wall1_common_theory/CP-W1-*.md`. I use the contact and jet specifications in 165:18–45, 193:20–59 and 198:33–65,88–154. The constructions below specialize or replace the steps in 166:35–75, 167:10–72, 196:16–26 and 197:24–74. In particular there is no assumed auxiliary, elimination identity, detecting column, price functional or transport theorem.

## 1. LOAD-BEARING PROVED

### A. The literal residual problem and the price test [implication | unchecked | universal] · exec: false

For every integer $n\ge0$ and every $a,b\in\mathbb Z_{>0}$ with $(a,b)=1$, set $c=a+b$, $Q=\prod_{p\mid abc}p$, $R=\log Q$, $H=\log c$, $\delta=1/(n+1)$, $\epsilon=1/(n+2)$. All unmarked logs are natural. Write $T_0(x)=x$, $T_{i+1}(x)=2^{T_i(x)}$, $L_n=(\log 2)T_2(12n+90)$. RA:15–18,28–30,40–49 takes exactly this prime product. Logging its positive sides gives $H-(1+\delta)R\le L_n$. For fixed $n$ this holds on all triples iff the least multiplier of EA:38–55,79–82 is at most $T_3(12n+90)$ by upward closure. The maximizing list at 84–92 would locate the test without giving the required bound on its value.

EA:11–31,57–64 gives height threshold $U_j=T_2(3\cdot2^{50j})$ for $j=\lceil64000/\eta\rceil$. Its default $\eta(\delta)=1/(n+3)$ gives cutoff $3^{U_{64000(n+3)}}$. Use the log theorem directly. At $n=0$ take $\eta=64000/128001<1/2$, since equality is excluded. For $n>0$ take $\eta=\epsilon$. Thus all remaining failures must satisfy
\[
 H>L_n,\qquad R<(1-\epsilon)(H-L_n),\qquad
 H<U_{j_*},\quad j_*=\max(128001,64000(n+2)).                 \tag{1}
\]
More sharply, put $\beta=1-R/H$. In (1) impose $H<U_{\max(128001,\lceil64000/\beta\rceil)}$ by taking $\eta=\beta$ if $\beta<1/2$ and the preceding endpoint otherwise. This uses the strongest applicable bin of that log theorem. The first two strict inequalities alone are exactly failure, including the intercept. Neither $H=L_n$ nor equality in the radical test fails.

**Test at the bottom first.** For three marks the least integer with $(E-2)\epsilon\ge4+2/E$ is $E=4n+11$ by testing it and its predecessor. Put $s=6^E$, $A=4Es^6$. At $n=0$, $E=11$, $s=362797056$ and $\log L_0=2^{90}\log2+\log\log2<2^{90}$. Charge the CP198 constants even in degree one. They are
\[
 a_0=2A,\quad a_{i+1}=a_i(a_i+1)/2,\quad D_e=2A+s(a_{s-1}-2A+s-1),
 \quad B_m=15E^2A,\quad \mathcal C=400(D_e+s+B_m+1)^2 .
\]
Since $2A\le s^9$, $B_m\le s^{12}$, $D_e\le3s(2A)^{2^{s-1}}$, we have $\log_2\mathcal C\le(30+9\cdot2^s)\log_2s\le2^{2s}$. In 193:21–35 even $u=1$ has $W_s'\ge s$, $R_{\rm par}\ge10^6$, $B\ge10^5sW_s'\log R_{\rm par}>s$. With 198:60–75, $C_*=\mathcal C+4$, $\rho=1/(10^4\mathcal C)$, $\zeta^{-1}=100(\mathcal C+1)$, $\kappa=10^4\cdot4\cdot4096C_*/(3\rho)$. Increasing $\mathcal C$ also raises the required $B$ via $\gamma B\ge10^{10}C_+(\zeta^{-1}+\log C_v)$. The printed width $u_0\ge4\cdot2^{2^{2s}}$ and $B=\mathcal C^{16}(u_0+s+1)^{s+1}\lceil\log_2(2(u_0+s+1))\rceil$ cost still more than the relaxed lower bounds.

In particular $X=n_{\rm aux} B> k_{\rm old}\ge\exp(128(\kappa+1)B)>\exp(128s)$. Already at zero the required
\[
 10000X+\log 2\ \le\ \log((\mathcal C+1)L_n)
\]
fails since $2^{2s+1}+2^{90}<e^{128s}$. In fact for every $n$, $50j_*\le800000 E$ and $800000 E+2< 3s$ at $11$ and thereafter by growth. Thus even $\log((\mathcal C+1)U_{j_*})<2^{2s+1}+2^{3s}<e^{128s}$. With $m_1=2$ in the field factor and $H_o=(\mathcal C+1)H$, the old lower bound $H_o\ge 2e^{10000X}$ misses the entire strip. Even $H_o e^{-399X}<\log2$, so no simulation prime fits. The printed $T_4(4s)$ also exceeds $U_{j_*}$ by taking two binary logs. A larger amplification cannot fix an empty prime interval.

### B. An explicit dual on a finite list [theorem | unchecked | class] · exec: false

Use any finite integer arrays of targets $S_a$ of size $r\times d_c$ including $S_1\ne0$, and helpers $D_i$ of size $r\times d_i$. Give each centre an **actual** nonzero integer feature vector $\lambda_i$ or $\lambda_*$ of the same length $m$. Form
\[
 E_a=\lambda_*\otimes S_a,\qquad W=[\,\lambda_i\otimes D_i\,]_i .
\]
Suppose for each distinct simulation prime $\ell$ and every $a$ each column of $E_1-E_a$ is in the column span of $W$ modulo $\ell^{b_\ell}$, $b_\ell\ge1$. Put $P_{\rm sim}=\sum b_\ell\log\ell$. For a matrix $V$ write $l(V)=\log\max(1,\max_j\|V_j\|_2)$ for Euclidean columns, $\|V\|_q$ for the finite entry maximum with $|q|_q=1/q$. Let $t_W=\operatorname{rank}_{\mathbb Q}W$, $C_W=t_W l(W)$. Assume both strict inequalities
\[
 C_W+\max_a l(E_1-E_a)<P_{\rm sim},\qquad
 C_W+\min_a l(E_a)+\sum_{q\ {\rm prime}}\min_a\log\|E_a\|_q<0. \tag{2}
\]
The finite norm of a zero matrix has logarithm $-\infty$. Then **every column of $E_1$ lies in the rational span of $W$**.

Take the first independent columns $W_0$ in any fixed ordering, then the first invertible row minor $B_0=W_0[I,:]$, $\Delta_0=\det B_0$ (empty determinant one). Any $(t_W+1)$-minor extending $W_0$ by a difference column is divisible by $\prod\ell^{b_\ell}$. Indeed subtract the indicated integral combination of all columns of $W$ in the last column. The determinant of the subtracted part is exactly zero over $\mathbb Q$, even if $\ell\mid\Delta_0$. The first bound and the product of the Euclidean column lengths force that minor to vanish. Now every minor extending $W_0$ by a column of $E_1$ is unchanged on replacing that column by its counterpart from **any** $E_a$. At each finite prime expand there along the last column and use integrality. At infinity use the column lengths. The second inequality makes the product of absolute values less than one, impossible for a nonzero rational number. If the initial columns already span the whole ambient space the conclusion holds directly. This proves the explicit dual
\[
 \boxed{\ \Delta_0 E_1=W_0\,\operatorname{adj}(B_0)E_1[I,:]\ }.       \tag{3}
\]
For rank zero read the right side as zero. The log absolute determinant is at most $C_W$, the replacement coefficients have log positive part at most $C_W+l(E_1)$. No inversion at a simulation prime occurs. No support lattice was changed. All minors use the same marked arrays.

For any residue prime $p\nmid\Delta_0$, a linear map on the feature blocks killing all $\lambda_i\otimes D_i$ must kill $\lambda_*\otimes S_1$. This costs only the actual rank. For instance, when using monomials, one may retain a basis of their **columns of values across the list** over $\mathbb Q$ selected from the monomials. Its span contains the others modulo every prime outside a nonzero basis minor. For the finite norm credit keep the constant first. This deals with dependencies from all incidence equations without assuming generic positions. The minor for a value basis of rank $m'$ has log size at most $m'(\log\max|\lambda|+\tfrac12\log m')$ by column lengths, with the maximum over all original entries.

### C. Which Witt interpolation does (3) obstruct? [implication | unchecked | class] · exec: false

For integers $s\ge1$ and $J\ge0$, take $v\ge1$ exposed integer coordinates $y$ per centre, reduce them in $W_s(\mathbb F_p)$ and set $P=p^{s-1}$. Use all $\lambda(y)=(y^I)_{|I|\le D}$ with integer $D\ge0$. Jets use arbitrary formal Witt increments, slot $j$ of weight $p^j$. The scalar entries of a common $d_c\times r$ matrix $G$ can be selected afresh for every $p$. Require $GS_1=I$ at the target and $GD_i=0$ at its helper through weight $JP$. Suppose
\[
 \deg_w G\le DP,\qquad
 \max_{\text{terms of }G}\sum_{j>0,h} p^j\,\deg_{Z_{h,j}}(\text{term})
 \ \le JP-v(P-1).                                               \tag{4}
\]
Under (2) no such matrix exists for $p\nmid\Delta_0$.

Here are the Witt facts used. The ghosts $\sum_{i\le j}p^i X_i^{p^{j-i}}$ determine triangular addition with slot $j$ equal to the two $j$-slots added plus lower terms of weight $p^j$. Integrality follows recursively since a ghost sequence satisfies $b_j\equiv\phi(b_{j-1})\pmod{p^j}$ for $\phi$ raising the variables to $p$th powers. Conversely the previously solved slots contribute precisely that residue, by $x\equiv y\bmod p^a\Rightarrow x^p\equiv y^p\bmod p^{a+1}$ for $a\ge1$. This test is closed under addition, negation and multiplication. The constant ghosts $p^j$ for the integer $p^j$ give zero slots below $j$ and a unit there after reduction, by the same recursion. Hence $W_s(\mathbb F_p)$ has characteristic $p^s$ and is $\mathbb Z/p^s$ by cardinality. Translation and its inverse have weighted degree at most $p^j$ in slot $j$.

At a centre reduce the base increments $x$ modulo $(x_h^P)_h$. Every surviving base monomial has degree at most $v(P-1)$. In this quotient the translated expression has positive-slot weight at most the second bound in (4), since base letters cost zero in this count and addition is triangular. Thus the jet test is an identity in **all** positive increment variables over the base quotient. Solve triangularly for the positive increments making the translated positive slots zero. For $G(Z_0,0)$ split the base exponents by Euclidean division,
\[
 G(Z_0,0)=\sum_{0\le r_h<P} Z_0^r G_r(Z_0^P).
\]
Modulo the base ideal at $y$, $Z_0^P=\bar y$ since the centre is prime-field valued. Take the unique remainder of coordinate degrees $<P$ in $x$ and evaluate that representative at $x=-\bar y$. This linear operation on the chosen representatives need not respect multiplication in the quotient. It gives $G_0(\bar y)$ and preserves constant answers. Thus one ordinary matrix of degree $\le D$ would pass the value tests. Its coefficient blocks contracted with (3) give $\Delta_0 I=0$ modulo $p$, a contradiction. This explicitly converts (3) to a dependence on the requested jet equations. For a polynomial already in $Z_0^P$ the value test alone suffices.

More generally suppose the total bound in (4) holds and $JP\ge v(P-1)$. Split at the positive-slot bound. Apply the same linear operation to both parts, first dropping coefficients above $JP$ and treating them as zero. For the upper part denote the extracted **products** with the respective probes by $B_*,B_i$. If the full decoder passes, then
\[
 \Delta_0 I=\Delta_0 B_*-[B_i]_{\rm selected}\operatorname{adj}(B_0)E_1[I,:].
\]
Here the same selected helper columns as in $W_0$ are used and $I$ in row subscripts is the chosen row set. The omitted high terms must supply full rank in this difference. A change of representatives by terms zero on the tested jets cannot evade this condition.

### D. Rational arrays inside the available height [implication | unchecked | class] · exec: false

The following construction uses any triple in A with $H>L_n$, ordering $a\le b$. Only the marked gain estimate first uses radical deficiency. It is a different rational interpolation test. It drops the elimination columns and the assumption that a single binary auxiliary generates the representatives. All arithmetic estimates and the dual are proved here. No consequence of the incompatible-data lemma is taken at the new parameters.

Set
\[
 k=128E^3,\quad Y=2^{22}E^5,\quad b_0=H e^{-8Y},\quad N=\lceil e^{12Y}\rceil,\quad
 \Theta_*=\lceil e^{H/k}\rceil,\qquad t=\Theta^{kA}.
\]
At zero $k=170368$, $Y=675496853504$, $\log L_0>2^{89}$, so $\log H>10000Y$. For successive $n$ the main term of $\log L_n$ grows by $4096$ while $Y$ grows by at most $(15/11)^5$. This proves the same bound everywhere. In particular the prime and grid budgets below are large even at the lower endpoint.

**Incidences.** Use $\xi=(a,c)$ and the three marks $X,Y'-X,Y'$ on the ordinary pair $(X,Y')$. For a hit $q^h\parallel x$ with $x=a,b,c$, $h\ge2$, set $u_q=\lceil h/(2E)\rceil$, $e=\lfloor h/u_q\rfloor$. Group by mark and $e$, forming $c_j=\prod q^{u_q}$ in that group and $y_j=x/c_j^e$. The finite $c_j$ have disjoint supports. Add one low contact $e=E$, $c_\infty=1$, $y_\infty=a$. Keep the variables of this last factor even when its value is one. Each contact has
\[
 L_i(\xi)=c_j^{e_j}y_j,\qquad b_j=A(e_j-1-e_j/E),\qquad 2\le e_j\le2E.
\]
These $b_j$ are integers. For $u_q=1$ the inequality $u_q b_e\ge A(1-2/E)(h-1)$ follows from $e\ge2$. Otherwise write $h=u_qe+r$, $0\le r\le u_q-1$. Then $u_q e\ge (2E-1)(u_q-1)+1$, giving $e\ge E$ and lower bound $(u_q-2)/E$ for the difference divided by $A$. Order one contributes zero.

Write each entry $z=\xi_i,c_j,y_j$ in independent digits $\sum_{\nu<m_z} Z_{z,\nu}\Theta^\nu$, $m_z=1+\lceil k\log z/H\rceil$, except $m_{c_\infty}=1+\lceil k(1-\log a/H)/E\rceil$. The base is another variable. The usual expansion exists since $\Theta_*^{m_z-1}\ge z$ (also in the exception). Every digit and base has log positive part $\le H/k+\log2$. Each polynomial has degree $m_z$ in every characteristic from its leading digit. The joint lengths obey
\[
 m_{\xi_i}\le k+2,\quad e_jm_{c_j}+m_{y_j}\le k+4E+2\le k(1+1/(16E^2)),\quad
 k+1\le f\le32Ek
\]
for the total variable count $f$, by at most $6E+1$ contacts and lengths $\le2k$. Thus direct substitution of a weight $2AP$ binary expression, **if** it has the perturbation divisibilities, fits $2Ak(1+1/(16E^2))P$. Indeed per contact truncate the expansion in the Witt difference $L_i(\xi)-c_j^{e_j}y_j$ through weight $P$. At a centre each slot $h$ of a ring expression vanishing there has increment order at least $p^h$. Expand in products with at least one increment and use separate weight $p^h$ in each multiplicand by ghosts, then addition. This proves agreement **through** $P$ and preserves $c_j(Z_0^P)^{b_j}$ separately as in 165. Below we construct representatives directly without requiring those binary divisibilities.

Use the blocks
\[
 m_1=t,\quad m_j^{\rm high}=t c_j^{b_j}\quad(j\text{ finite}),\qquad m_{\rm low}=c_\infty^{b_E}.
\]
Hereafter $m_a$ with a block index means the whole block polynomial. Its coefficient sum is $\le(2k)^{2EA}$ and degree $\le3kA$, or $\le kA$ for low, by $b_j\le Ae_j$ and the length bounds. Put
\[
 B_f=\log t_*+\sum_{\rm finite} b_j\log c_j,\qquad B_\infty=(\deg m_{\rm low})H/k .
\]
Always $B_f+B_\infty\le6AH$ using $\sum_{\rm finite}e_j\log c_j\le3H$. For (1),
\[
 \begin{aligned}
 B_f+B_\infty
 &\ge AH+A(1-2/E)(3H-R-\log 2)\\
 &> (3+4/E^2)AH-A\log 2 .                                      \tag{5}
 \end{aligned}
\]
Indeed the finite term collects $\log(abc)-R$, the low term supplies at least $(1-2/E)A(H-\log a)$, and $b\ge c/2$. Finally $(1-2/E)(2+\epsilon)=2+4/(E(E-3))$. This is the same pair at all places.

**Prime supply and choice order.** Pick $N$ distinct simulation primes $\ell$ with $\log\ell\in[b_0,2b_0]$ avoiding $t_*\prod c_j$. For $m=\lfloor e^{2b_0}/2\rfloor$, $\binom{2m}m\ge2^m$ by its product, with each prime power dividing it at most $2m$ by the factorial floors. Thus there are at least $m\log2/\log(2m)-e^{b_0}>e^{3b_0/2}$ candidates. At most $5AH/b_0$ are excluded. No field denominator occurs.

The finite construction also chooses a set $\mathcal P$ of $\lceil e^Y\rceil$ primes $p$ avoiding the same factors with
\[
 B'=b_0e^{-2Y},\qquad B'/10<\log p\le3B',\qquad \sum_{p\in\mathcal P}\log p<b_0.
\]
They may all split in $\mathbb Q(i)$. Here is an elementary supply proof also giving the unbounded log-sum to maximum-log ratio in every tail for the later, varying primes. For $B'$ large put $m=\lceil e^{B'}\rceil$ and multiply $j^2+1$ for $m<j\le2m$. Log product is at least $2mB'$. At any prime power there are at most two roots (simple lifting for odd primes and no roots modulo four). Hence each prime contributes at most $2m\log p/(p-1)+6B'$. Up to $x=e^{B'/10}$ the sum is $\le8m\log x+6B'x$ since $\sum_{p\le x}\log p/p\le2\log x$ by counting multiples in $\lfloor x\rfloor!$. Each larger prime contributes $\le6mB'/(x-1)+6B'$. Thus there are $>e^{B'/20}$ larger primes, all of log $\le3B'$, having a square root of $-1$ lifting by the nonzero derivative. Exclusions cost at most $50AH/B'$ in this interval. The inequalities follow from $\log H>10000Y$. Sending $B'$ separately to infinity after fixing any finite exclusions proves the tail assertion.

**Actual lifts.** For each $\ell$ work modulo $M_\ell=\ell^s\prod_{p\in\mathcal P}p^s$, with $\log M_\ell\le3s b_0$. The product may be empty for just the varying-prime result. Lift $\Theta,c_j$ in their target classes. Let $\Pi=\prod_j c_j^{e_j}$ at the lift. Lift $\xi_*/\Pi$ coordinatewise modulo $M_\ell$ using the unit inverse and multiply by $\Pi$, then compute every quotient by exact division. Thus all ring equations hold and target congruences persist. Choose all digits of order $\nu>0$ in their target classes, subject to the modifications below at $\mathcal P$ only. Define the units digit by exact subtraction. It can be signed. Equality modulo $\ell^s$ holds in every coordinate. Every $m_a$ is a unit at $\mathcal P$ and at the assigned $\ell$.

Reserve $g=\lceil(12Y+2)/((s-1)\log2)\rceil$ of the $k$ higher digits of $\xi_2$ as visible coordinates. At zero $g=32235\le k$ (the ceiling also follows using $0.69314718<\log2<0.69314719$ by the series for $2\operatorname{artanh}(1/3)$). The capacity $k(s-1)\log2/(12Y+2)$ increases with $E$, so $1\le g\le k$. Give the target the all-zero word and the helpers distinct other binary words on $g(s-1)$ positions. At each $p\in\mathcal P$ choose the visible digits to have Witt vectors equal to their target plus the word, slot zero of the word being zero in every coordinate. This specifies integer residues modulo $p^s$. Chinese remaindering is independent across digits and primes. The recomputed units digits need no prescribed residues at $\mathcal P$.

In addition make the bases $\Theta_\ell$ distinct and different from $\Theta_*$. In the $g$ visible coordinates make evaluation on monomials of side degrees $<d=\lceil(N+1)^{1/g}\rceil$ have row rank $N+1$ over $\mathbb Q$. Start with the target. Before each new row a nonzero polynomial in that box annihilates earlier rows by dimension. On the product of any $d$ representatives in each required progression it cannot vanish everywhere, by iterated univariate interpolation. Choose such a row. Bases need at most $N+2$ representatives. All these choices use positive representatives of log $\le4s b_0$. Since $\sum e_j\le14E^2$, $\log\Pi\le56E^2s b_0$. Taking the two quotient lifts before multiplying back in $[1,M_\ell]$ and bounding the digit sums by $2k$ terms gives
\[
 J(z_\ell):=\log\max(1,\|z_\ell\|_\infty)\le20ks b_0 .
\]
Indeed the integer pairs and contact quotients cost at most $(56E^2+4)s b_0$ and the higher-digit sums at most $8ks b_0+\log(2k)$. No hypotheses on random residues or on possible failures having generic digit patterns enter here.

### E. Probe cost, precision and the resulting dependence [implication | unchecked | class] · exec: false

On exactly D's labels set $J=8f$, $j_0=4f$, $T=100E^2 J$, $\rho=J/T$, $d_L=(3+2/E^2)A$, $d_H=5A$. For a block use $d_a=d_L$ or $d_H$ respectively and put
\[
 h_a=m_a^{T-3J},\quad L_a=\lfloor kd_aT\rfloor+J-\deg h_a,\qquad
 S_{z,a}[(a,I),R']=[u^{R'}]h_a(z+u)(z+u)^I,\quad |I|\le L_a .
\]
Use disjoint blocks, zero elsewhere. $L_a\ge J$. Target $S_a$ at $z_*$ has $|R'|\le j_0$. Helpers $D_{\ell,a}=S_{z_\ell,1}-S_{z_\ell,a}$ for $a\ne1$ have $|R'|\le J$. In particular
\[
 r=\sum_a\binom{f+L_a}f,\quad d_c=\binom{f+j_0}f,\quad d_i=\binom{f+J}f,\quad
 \log(r/d_c)\le\log r\le\log(6E+2)+f\log(6kAT+1)<Y/8.
\]
The target blocks are injective on columns, since the ordinary monomials through $J$ give all jets on translation and $h_a(z_*)\ne0$. There are $<e^{13Y}$ probes. To translate the coefficient $R'$ use the helper column $I'$ with multiplier $\binom{I'}{R'}(z_*-z_\ell)^{I'-R'}$ for $I'\ge R'$ componentwise. Its log positive part is at most $J(\log2+\log(1+\|z_*-z_\ell\|_\infty))$. The omitted orders give at least $s(J+1-j_0)$ powers of $\ell$. This proves that precision for the differences $S_1-S_a$. On tensoring with ordinary monomial values in any $v\le f$ selected coordinates, take the minimum with $s$ for label motion. Thus (2) may use $b_\ell=s$, $P_{\rm sim}\ge s e^{4Y}H$. There is no assumed congruence between different helpers.

For any centre $z$ an entire translated row has coefficient sum at most
\[
 (2k)^{2EAT}(1+\|z\|_\infty)^{kd_aT+J}.                         \tag{6}
\]
At infinity for the target this gives log entry cap $6ATH$. In the low block at least $T-4J$ factors of $m_{\rm low}$ are constant in every term, each of value one. Selecting them in at most $2^T$ ways permits subtracting $(T-4J)\deg m_{\rm low}$ from the exponent in (6). Hence
\[
 \log\|S_{\rm low}\|_{\max,\infty}\le d_LTH-(T-4J)B_\infty+ATH/(20E^2).
\]
Indeed the extra terms are bounded by $JH/k+2(kd_LT+J)\log2+T(2EA\log(2k)+\log2)$ using the target digit bound. At finite primes the minimum over the high blocks has log sum $\le-(T-4J)B_f$, since the same number of factors is retained and each finite contact support is disjoint from the other finite contacts. The common $t$ counts once even on overlaps. Therefore (5) yields
\[
 \min_a\log\|S_a\|_{\max,\infty}+\sum_q\min_a\log\|S_a\|_q
 \le -ATH/E^2 .                                                 \tag{7}
\]
The margin after paying $4J(B_f+B_\infty)\le24JAH$, the $1/20$ error and $AT\log2$ exceeds the stated unit in $ATH/E^2$.

**Application to the actual list.** For every choice of $1\le v\le f$ coordinates take any integer $0\le D\le kAT/(8E^2)$, in particular $D=8AT$. For (2) include the constant among the $m=\binom{v+D}v$ ordinary monomials. Then
\[
 \log m<Y/8,\quad t_W\le mr<e^{Y/4},\quad
 l(W)\le e^{Y/4} b_0,\quad
 \max_a l(E_1-E_a)\le e^{Y/4}H .
\]
For detail, $\log k\le2E$, $\log A\le12E$, $\log T\le3E$, $\log(6kAT+1)<19E$ by substitution at $11$ and the decreasing ratios $\log E/E$ thereafter. Thus $(f+1)19E<Y/8$. To (6) in logs add $D J(z)$ for monomials, $\log2$ for subtraction and $\tfrac12\log(mr)$ for column lengths. At helpers this costs at most
\[
 2EAT\log(2k)+(5kAT+J+D)(20ks b_0+\log2)+\log2+Y/8
 < e^{Y/4} b_0
\]
using $\log s<2E$. The analogous target estimate gives the displayed difference bound. In the second inequality of (2) the extra target cost over (7) is at most $D(H/k+\log2)+Y/8\le ATH/(3E^2)$, with finite norm unchanged. Finally $C_W\le H e^{-7Y}$, proving both strict tests. All estimates here use $T$ fixed before the residue primes, with no need for $T\ge H_o$.

It follows that **if a failure exists**, for every sufficiently large $p$ even the full $f$ first slots, free coefficients over $\overline{\mathbb F}_p$ and arbitrary fitting to this one list cannot give the decoder with (4). There are finitely many coordinate choices and degrees, so the exceptional primes can be united. This also applies to any representatives yielding such a decoder. The dependence uses neither a unit grid nor a fixed characteristic-zero polynomial chosen before the triple. For a new compression by integral features one can apply (2) directly with their actual heights and precision. Polynomial substitutions into first slots must pay the composed degree. No bound on unrestricted higher-slot polynomials is inferred.

### F. Common decoders and separate representatives [theorem | unchecked | class] · exec: false

Use the same target and lifts, even without (5). At a residue prime where the blocks are units, suppose there are scalar polynomials $H_i$ in the visible slots, one per **centre** including $*$, congruent to $\mathbf1_{i=j}$ through weight $JP$ at every centre $j$. The following formula keeps helper products nonzero. For $|\alpha|\le j_0$ set
\[
 Q_{i,a,\alpha}(X)=
 \left[\frac{u^\alpha}{h_a(\bar z_i+u)}\right]_{\le J}\bigg|_{u=X-\bar z_i},\qquad
 G[\alpha,(a,I)]=\sum_i H_i\,[X^I]Q_{i,a,\alpha}(X).
\]
Here $X$ denotes the $f$ ordinary variables and the bar means first slots. The inverse is a finite geometric series at a unit. Since $\deg Q\le J\le L_a$, the row pairing with $S_{z_j,a}$ gives exactly $[u^{R'}]u^\alpha$ through the required Witt weight. Consequently $GS_a=I_{d_c}$ at the target for every block, and the full helper responses equal $[I_{d_c}\ 0]$ for every block in degree order. Thus $GD_{\ell,a}=0$ on all helper jets. This uses a single polynomial matrix with no free label input at evaluation.

Put $U=Z_0^P$ in all $f$ variables. Even the separate polynomials
\[
 F_a=h_a(U)\sum_{|I|\le J}G[0,(a,I)]U^I
\]
agree with one through weight $JP$, since $U=\bar z_i+\Xi_0^P$ after translation. They retain $T-3J$ copies of each prescribed block, hence in particular $c_j(U)^{b_j}$ for its own contact with agreement through $P$. Their weights are at most $\deg_w G+(\deg h_a+J)P$. The contact equations hold at centres only. No product of the separate divisors was extracted from an interpolant.

**For every sufficiently large $p$ with all labels fixed.** Use just the base $\Theta$, distinct at the $N+1$ centres. The ordinary Lagrange cardinal $L_i$ has degree $N$. Alternatively use the $g$ exposed digits, inverting the first nonzero square evaluation minor from D. This gives ordinary cardinals of total degree $d'=g(d-1)$ in place of $d'=N$. In either case take
\[
 H_i=\mathcal B(L_i(Z_0^P)),\qquad
 \mathcal B(x)=x^{J+1}\sum_{j=0}^J\binom{J+j}j(1-x)^j .
\]
The truncated inverse at one and the factor at zero give the desired congruences, with $\deg_w G\le (2J+1)d'P$. At one coordinate the sharper degree $((N+1)(J+1)-1)P$ follows by taking $\prod_{h\ne i}(x-y_h)^{J+1}$ times its local inverse through order $J$ at $y_i$, then substituting $x=Z_0^P$. In the ordinary address variable any cardinal needs degree at least $N(J+1)$ by the other roots. The $g$-coordinate box still has $d\ge e^{12Y/g}$, so its displayed cap far exceeds $8AT$. The dual in E rules out cutting the actual decoder back to that cap under (1).

**For every $p\in\mathcal P$ with the low degree budget.** Write $w_{ihj}$ for the assigned bits, $1\le h\le g$, $1\le j<s$. Use Witt subtraction on the exposed coordinates with centre $y_i$. Define
\[
 V_i(Z)=\prod_{h,j}\left(1-(1-2w_{ihj})(Z_h-y_{ih})_j\right)^{JP/p^j+1}.
\]
At a different word choose a coordinate where it differs and the **first** differing slot there. All lower slots of that difference are zero. Hence after translation the displayed slot is $1-2w_{ihj}+\Xi_{hj}$, by triangular addition without a lower carry from the difference. That factor has increment weight $>JP$. At its own centre $V_i$ is a unit with constant one. Multiply by the inverse of its translated series through weight $JP$, translated back by Witt subtraction. This gives $H_i$ as required, with
\[
 \deg_w G\le [g(s-1)(J+1)+J]P\le ATP
\]
since $g\le k\le s$ and $A=4Es^6$. The resulting $F_a$ fit $kd_aTP$ in both types of block by the bounds on $\deg m_a$. In particular this construction pays for moving lower slots under Witt addition. Treating a raw higher-slot difference as a translated increment at arbitrary centres would fail. The binary codes cost exactly $g(s-1)$ bits per centre, with no adjustment after choosing the lifts. This construction only covers the chosen finite $\mathcal P$.

**Coefficient and movement costs.** Here are explicit upper bounds, including costs not used by the integer determinant. With $Z_i=1+\|z_i\|_\infty$, put $U_{ia}=\log\|h_a\|_1+\deg h_a\log Z_i$ for the ordinary coefficient sum. A rational $Q_{i,a,\alpha}$ before reduction has denominator dividing $h_a(z_i)^{J+1}$ and log numerator coefficient sum at most
\[
 (J+1)(U_{ia}+\log2)+J\log Z_i+\log(J+1).
\]
Indeed clear the geometric series termwise, use $\|h_a(z_i+u)\|_1\le e^{U_{ia}}$ and then translate the truncated polynomial. A common denominator over centres and blocks costs at most $\sum_{i,a}(J+1)U_{ia}$ in logs. With $M=N+1$, $Z_{\max}=\max_i Z_i$, Cramer's rule for the ordinary cardinals gives a common denominator and numerator sums each of log positive part at most $B_L=M(\log M+d'\log Z_{\max})$. Clearing $\mathcal B$ costs at most $(2J+1)(B_L+4)+\log(J+1)$ in log numerator and denominator by binomial expansion. For the sharper univariate formula use common denominator $\prod_{h<i}(y_i-y_h)^{2J+1}$ up to sign. Indeed each inverse difference receives at most $J$ extra powers, and expanding the reciprocal costs at most $\sum_{j=0}^J\binom{N(J+1)+j-1}{j}$ summands. With $B'_{L}=(2J+1)M^2\log(2Z_{\max})$ both its log denominator and log numerator sum are $\le 4B'_{L}$ by multiplying the remaining factors and translating. For $G$ add the chosen cardinal bound, the common $Q$ denominator bound, the maximum $Q$ numerator bound and $\log M$. To form $F_a$ add $\log\|h_a\|_1+\log r$. The varying-prime formulas exclude only prime factors of these nonzero denominators and the block values. The sizes give the corresponding bound on the sum of excluded log primes.

For the finite-prime construction all scalar operations occur over $\mathbb F_p$. Representatives of reduced coefficients cost $\le\log p$ per entry. With $\deg_w G\le LP$ the number of monomials per entry is $\le\prod_{j=0}^{s-1}(1+\lfloor LP/p^j\rfloor)^g$ (replace $g$ by one in the one-coordinate formula). Multiply by $rd_c$ for the matrix. For the finite $F_a$ use the same bound with $f,kd_aT$ in place of $g,L$. These size bounds grow with $p$. For the slot energy with cost $jp^j$, the ordinary cardinals after substitution and the factors depending only on $U$ have energy zero. The binary construction has energy at most $(s-1)[g(s-1)(J+1)+J]P\le ATP$ for both $G$ and $F_a$, by the weight bound and $g\le s$. The ordinary matrix has at most $r\binom{v+D}v$ rows after feature expansion, and $\sum_i d_i$ helper columns. Coordinate selection has coefficient height zero. The determinant and jet contractions are local linear algebra, with no geometric transport. If moving indices a distance $d_{\rm move}$ under the wire rule of 193:10–13, an index of size $b$ costs $d_{\rm move}\log b$. Here raw visible words have size $p^{sg}$, restricted centre labels $M$, probe rows $r$, ordinary columns $d_i$ or $d_c$, and a complete monomial index the product above. Sending separate indices adds the respective costs. A centre tag alone does not evaluate a moving jet. No free $p$-dependent wire, equal-fibre transport, hidden-coordinate access or subtraction of a growing wire is used in (2). In the old geometry even the exposed mask charges are $a_L n_{\rm aux}\log m_-+a_T n_{\rm aux}\log m_+$ besides $\ell_{\rm geom} n_{\rm aux}\log D_{\rm occ}+a_T\log d_c$ and the position charge $s_A\log\lceil e^{100X}\rceil$ (193:64–71,84–96). Dropping them would still leave the empty interval in A. No estimate here supplies those masks for the new probes.

### G. Satisfiers, exclusions and boundaries [theorem | unchecked | instance] · exec: false

**A nonconstant visible dependence.** Take $S_1=(1,0)^t$, $S_2=(0,m)^t$, $m=10^{32}+99$, $y=1003$, $\lambda=(1,y)^t$. For primes $\ell<100$ take $m_\ell,y_\ell$ least positive residues modulo $\ell^2$ and $D_\ell=(1,-m_\ell)^t$. These are value probes at the contact $x=m^2\cdot1$ and its lifts $x_\ell=m_\ell^2$ with a separate visible base $y$. This tests B alone. Every helper feature column has length $<(1+1003)(1+10000)<2\cdot10^7$. In (2) the first test follows from
\[
 (2\cdot10^7)^4(1+y)(1+m)<10^{65}<\prod_{\ell<100,\ \ell\ {\rm prime}}\ell^2 ,
\]
where the last product is the square of $2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29\cdot31\cdot37\cdot41\cdot43\cdot47\cdot53\cdot59\cdot61\cdot67\cdot71\cdot73\cdot79\cdot83\cdot89\cdot97$. The first independent columns correspond to $2,3,5,7$ and form
\[
 C=\begin{pmatrix}1&1&1&1\\-3&-1&-24&-24\\3&4&3&23\\-9&-4&-72&-552\end{pmatrix},\qquad
 C(11028960,-10080000,-979620,21000)^t=-9660(1,0,1003,0)^t.
\]
Here $\det C=-9660$. The formula alone proves dependence away from its prime factors. For (2) with the whole $W$, $y_\ell\le1003$, $m_\ell\le97^2$, so $\sqrt{1+1003^2}\,[1004(1+97^2)]^4<10^{32}<m$. With only the helper at two, the constant row $(1,1/3)$ passes target 1 and kills that helper in characteristic zero. Such a list is excluded by (2).

For an actual large arithmetic control take $a=1$, $c=2^m$, $b=c-1$ with $m\log2>L_n$. Keeping the same profiles, the archimedean contact and the hit at two already give $B_f+B_\infty\ge AH+(1-2/E)A(2H-\log2)$. This suffices for (7) with the **test** low cap $5A/2$ instead of $(3+2/E^2)A$ by the same inequalities. Thus the signed argument has nonempty applications without postulating failure at the printed cap. Neither this variant nor the array example is evidence of a Row 02 failure.

**Normalization only.** For $x_i=a,b,c$, $d_i=x_i/\operatorname{rad}x_i$, put $t'=d_1d_2d_3$. Pairwise coprimality gives $d_1\mid x,d_2\mid y,d_3\mid x+y$ iff $t'\mid ay-bx$. An independent row has norm $|x|/a+|y|/b\ge t'/(ab)=c/Q$. Solve $ay-bx=t'$ and translate by $(a,b)$ into $-1<x/a\le0$. Then $y/b=x/a+c/Q$, giving equality when $c/Q\ge1$ and norm $<2$ otherwise. Thus the cap $e^{L_n}Q^{1/(n+1)}$ is exactly the original problem. At $5+27=32$, $(d_i)=(1,9,16)$ and $(-2,18)$ gives $5\cdot18+27\cdot2=144$, $2/5+18/27=16/15$. The zero row is excluded and $c/Q=1$ is the equality boundary of the sign argument. No support determinant degree has been replaced by a one-sided norm.

**Order controls.** For the fixed binary degree comparison in OBS:100–106 the arithmetic margin $3b_e/(Ae)-2$ at $E=11$ is $7/55$ for $e=5$ ($117/55$ required) and $-1/44$ for $e=4$. At $E=15,e=4$ it is $1/20$. At four for $E=11$, a diagonal of $X^{2A},Y'^{2A},(X+Y')^{2A}$ allows a strict rank saving on an isolated grid. Keep words with fraction of the vanishing letter $<29/88$ in a tensor power. The tail has valuation at least $4\cdot2A\cdot29/88$ per copy at depth four. The retained fraction is exponentially small by applying the exponential moment to the binomial with mean fraction $1/3$ (the derivative of the log bound at zero is $29/88-1/3<0$). At five the arithmetic demand exceeds degree. This checks the comparison only. No uniform order theorem from OBS is used in B–F.

### H. Large amplification does not remove the dependence [theorem | unchecked | class] · exec: false

Here is a version using a whole set of target jets. For **every** integer $T\ge800 E^2 f$ in D–E take $J=\lfloor T/(100E^2)\rfloor$, $j_0=\lfloor J/2\rfloor$. All actual centres stay fixed. Under (1), for every $1\le v\le f$, $D=\lfloor kAT/(8E^2)\rfloor$, no matrix with $\deg_w G\le DP$ and positive-slot weight $\le JP/2$ passes for sufficiently large $p$ (the excluded primes can depend on $T$). A second application below is to the **original** rational CP193 hypotheses 1–3 at their own scales, whenever met, without deriving them from a failure.

**Extract more jets.** Let $j=\lfloor J/8\rfloor$ and suppose $J\ge8v$. In C replace the base ideal by $(x_1^P,\ldots,x_v^P)^{2j+1}$. The largest surviving base weight is $2jP+v(P-1)$, so there is still enough precision. After setting the translated positive slots to zero the quotient is free over the ordinary truncated ring in $x_h^P$ of total order $\le2j$, with basis $(\bar y+x)^r$, $0\le r_h<P$, by triangular change from the remainder monomials. The coefficient of basis member one now gives the full ordinary jet of $G_0$ through order $2j$.

Use the visible column $\tau_{y,\alpha}=([u^\alpha](y+u)^I)_{|I|\le D+j}$. Take $W$ with columns from $\tau_{y_i,\beta}\otimes D_i$, $|\beta|\le2j$, and $E_a$ from $\tau_{y_*,\alpha}\otimes S_a$, $|\alpha|\le j$. Set $q=d_c\binom{v+j}v$. A solution requires all $q$ columns of $E_1$ independent modulo $W$ in the residue field. Indeed the coefficient rows of $(X-\bar y_*)^\nu G_0(X)$ for $|\nu|\le j$ kill the helper columns and stack to the identity on these $q$ columns. This multiplication is essential to get the factor $\binom{v+j}v$. The lifted differences are in the span of $W$ modulo the lesser of the original probe precision and $\ell^{s(j+1)}$ by the same Taylor translation as in E, applied now also to the visible monomials.

**Volume estimate.** Write $r_0=\operatorname{rank}W$, $u$ for the rank added by *all* differences together, $t_1$ for that added next by $E_1$, all over $\mathbb Q$. Let $h_W=l(W)$, $h_D=\max_a l(E_1-E_a)$, and let $-G_s<0$ upper bound $\min_a l(E_a)+\sum_{p'}\min_a\log\|E_a\|_{p'}$. With $P_{\rm sim}$ now using the lesser precisions,
\[
 u(P_{\rm sim}-h_D)\le r_0 h_W,\qquad
 t_1G_s\le r_0 h_W+u h_D.                                      \tag{8}
\]
Choose independent columns in that order. In a nonzero minor for the first two groups subtract arbitrary matching combinations of the full $W$ at each prime. This leaves its determinant unchanged, gaining a power on **each** of the $u$ columns. For a minor including the third group replace all $t_1$ target columns simultaneously by their counterparts at the best block at each place. These replacements differ by columns in the first two groups' span. Use column lengths at infinity and expand the determinant at finite primes. This proves (8) by the product formula. If $u+t_1<q$, take a basis of $W$, then successive independent $E_1$ columns up to the first dependent one. Apply the cofactor formula (3) with that enlarged basis to this column. It gives a nonzero target coefficient away from the basis determinant, whose log absolute value is $\le r_0h_W+q l(E_1)$. This is the desired dual for arbitrary amplification.

**New parameters.** Put $h=TH$. Now $j\ge T/(1600 E^2)$, and comparing binomial factors gives
\[
 \frac{r_0}q\le\frac r{d_c}\frac{\binom{v+D+j}v}{\binom{v+j}v}
 \le (6E+2)(1+2400kAE^2)^f(1+200kA)^v<e^{Y/4}.
\]
Here $L_a\le 6kAT$, $j_0\ge T/(400E^2)$. The log of the total row count is bounded by $\log(6E+2)+2f\log(8kAT+1)\le e^{Y/4}T$, using $\log T\le T$. For extensions to $\tau$, replace the visible height term in E by $(D+j)(J(z)+\log2)$ from the binomial coefficients. Its target contribution is $\le ATH/(4E^2)$, and the new row-length correction is $\le e^{Y/4}T$. Inequality (7) continues to hold by $J/T\le1/(100E^2)$. Thus $G_s\ge h/2$, $h_W\le e^{-7Y}h$, $h_D\le e^{Y/2}h$ by (6) and $20ks b_0$ at the helpers. Also $P_{\rm sim}\ge s(j+1)e^{4Y}H\ge e^{3Y}h$. Substitution in (8) gives $u<q e^{-9Y}$ and $t_1<q e^{-6Y}$. No factor growing like $T^v$ survives in this rank comparison.

**Original parameters.** Alternatively take any rational data satisfying exactly 193:20–53 with $H$ there denoted $H_o$, $C_*,\rho,\zeta$ as at 198:62, and $T\ge H_o$, $D=\lfloor C_*T\rfloor$, $J=\lfloor\rho T\rfloor$. Take any $1\le v\le f$ exposed coordinates. Here $h=TH_o$. From 193:26–35,
\[
 R_{\rm par}\ge\max(10^6,C_*,1/\rho,1/\zeta),\quad
 B\ge10^5\log R_{\rm par},\quad k_{\rm old}\ge e^{128B},\quad
 H_o\ge 2e^{10000X},\quad v\le n_{\rm aux}/256.
\]
Thus $J\ge8v$, $j\ge\rho T/16$, $r_0/q\le e^{n_{\rm aux}}(1+16C_*/\rho)^v\le e^{2X}$. The log row count is at most $T+v\log(1+(C_*+1)T)\le4XT$. In the signed target norm the addition is bounded by
\[
 (C_*+1)T(2H_o/k_{\rm old}+\log2)+2XT\le\zeta h/4
\]
using $C_*+1\le2e^{B/10^5}$ and $\zeta\ge e^{-B/10^5}$. At helpers replace $2H_o/k_{\rm old}$ by $e^{-390X}H_o$. Including the original probe bounds gives $G_s\ge3\zeta h/4$, $h_W\le e^{-140X}h$, $h_D\le4h$. The precision is at least $e^{-10X}T/2$ and $P_{\rm sim}\ge e^{490X}h/2$. Hence (8) yields $u<q e^{-600X}$ and $t_1<q e^{-130X}$. This excludes the stated compressed subclass even for arbitrary probes satisfying those numerical hypotheses. It makes no use of 193:54–154 as a theorem and does not test an unrestricted higher-slot decoder.

### I. Can the finite code be chosen afresh at each prime? [theorem | unchecked | class] · exec: false

There is an obstruction even to changing the coordinates by **prime-dependent Witt ring polynomials** and making adaptive tests. This result requires only D's heights and congruences, for every $H>L_n$, with no radical assumption. Fix D's original labels. Put $T_b=800E^2 f$, $D_b=\lfloor kAT_b/(8E^2)\rfloor$. For any $p$ with $\log p>H e^Y$, consider a decision process following the target. Start with all centres. At any step on the remaining centres choose an arbitrary Witt **ring** polynomial of ordinary ring degree $l\ge1$ in the $f$ inputs with arbitrary coefficients in $W_s(\mathbb F_p)$. If all values agree modulo $p^j$, $0\le j<s$, split on the next digit and keep the target class. Let $b\ge2$ be the number of distinct outcomes on this set. Assume $l(b-1)\le D_b$. No sequence of $\le e^Y$ such steps isolates the target. This includes decoding a new common binary word one slot at a time in any order that has already matched the lower slots of that coordinate. It allows fresh tests at each node.

To prove it, lift the ring coefficients to integers and evaluate the resulting polynomial $F$ on the current integer labels. Then $t(z)=(F(z)-F(z_*))/p^j$ is integer on the list. Equality of the lower slots gives this congruence, and its reduction modulo $p$ distinguishes exactly the next slots, since the difference has vanishing lower slots. For the set of nonzero outcomes represented by integers $a$, form
\[
 q(z)=1-\prod_a(1-t(z)/a).
\]
This rational polynomial has degree $\le D_b$ and $p$-integral **values** reducing to the indicator $w$ of the discarded centres. Its coefficients may have denominators divisible by $p$. Take the ordinary monomial evaluation matrix $V$ of degree through $D_b$ on this sublist, with centres as rows. If its rank is $m$, every order-$(m+1)$ minor with one appended column $w$ is zero modulo $p$ by replacing $w$ by the values of $q$ first over $\mathbb Q$. The matrix has $m\le e^{Y/8}$ by E and the log absolute value of any nonzero such minor or order-$m$ basis minor is at most
\[
 (m+1)\log(m+1)+D_b(H/k+\log2+20mks b_0)<H e^{Y/2}.
\]
Indeed there is at most one expensive row. Thus all the augmented minors are exactly zero. Take an integral nonzero basis minor $\Delta$ of $V$. Cramer's rule makes $\Delta w$ the values of an integer polynomial on this whole sublist. Each discarded helper was congruent to the target modulo its $\ell^s$, so $\ell^s\mid\Delta$. This step discards at most $H e^{Y/2}$ in the sum of $s\log\ell$. Even $e^Y$ steps cannot pay the initial $\ge sH e^{4Y}$. The proof uses only one row per distinct simulation prime. In particular $g(s-1)\le k s<e^Y$ binary tests of linear coordinates lie within this budget. Arbitrary scalar polynomials in Witt **slots** need not admit the low ring-degree lift used here.

**Small boundary separating the two kinds of decoder.** Use the value probes of G with $s=2$, $p=5$, $(y_*,m_*)=(25,1)$, $(y_2,m_2)=(5,1)$ and $(y_3,m_3)=(160,37)$, with indices $2,3$ denoting simulation primes. They meet the congruences modulo $4,9$ respectively, also at the contacts $x=m^2$. The one visible coordinate $y$ reduces to $(0,0),(0,1),(0,2)$ in $W_2(\mathbb F_5)$. On first slots alone $2D_2-D_3=S_1$ modulo five at the same visible input. Through weight $P=5$ the full common row
\[
 (1,\ 1+2[x(x-1)/2]^2(1-3(x-2))),\qquad x=Z_1
\]
passes both target normalizations and kills both helpers. Indeed its second entry takes values $1,1,3$ and has zero first derivative at the three slots. There is no lower carry at these centres because their first slots are zero. This is a finite arithmetic witness, outside the large-prime and size assumptions of I. More generally $(Z_1-1)^{J+1}$ at $(0,1)$ in length two vanishes through $JP$ but setting $Z_1=0$ yields a nonzero constant. This is why the weight restriction in C cannot simply be deleted from the extraction proof.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**Open rational step [conjecture | unchecked | universal] · exec: false.** The objective is to exclude (1) for all $n$. B–E give one precise sufficient lemma that would do so. From the actual factorization of **each** putative failure, construct, for the fixed labels of D and $T_b$, normalized jet solutions within (4) and $D=8AT_b$ at an unbounded set of primes. Even one prime avoiding $\Delta_0$ for the chosen visibility suffices. This lemma would contradict (3) and is unproved. Simply requesting an independent row at the cap in G is circular. F supplies either more degree or the wrong prime quantifier. I excludes a natural way of repairing the latter. These are obstructions to methods, with no deficient triple produced.

**Unrestricted test [equivalence | unchecked | class] · exec: false.** For a specified prime and visible variables, take the monomial list of weight $\le8AT_bP$. For each centre and each increment monomial of weight $\le JP$ take the column of its coefficients in the Witt translates of this list. Tensor these columns with the corresponding probe columns. Stack the helper columns and the positive-order target columns as $V_p$, and the constant target columns as $C_p$ (target 1). The exact test is
\[
 \operatorname{rank}[V_p,C_p]-\operatorname{rank}V_p=d_c .
\]
Indeed a decoder is a left inverse of $C_p$ on the quotient by $V_p$, extended to a basis. Failure gives the dual immediately. For the stronger simultaneous target test, append the constant target differences and all other positive target columns to $V_p$. This finite criterion does not prove either outcome uniformly. Even proving full higher-slot solvability with fixed labels in every tail would require a **separate** comparison between the resulting residue identities and the signed integer gain at the new prices. The missing step in that approach is a bound on the high-term difference in C that prevents full rank. No such bound follows from (8). The comparison in CP193 at its original height cannot be substituted.

**Field scope.** The one-field construction used integer representatives and ordinary factorial-free Taylor maps. At fixed $r,E$ in 198:39–54, $\phi(g)=g^{s+1}\log(2g)$ gives $G(d)=O_{r,E}(1+(\log(e+\log d))^{1/(s+1)})$ by $\log(2g)\ge\log2$ for $g\ge1$. Thus $\log\Psi(d)=\log d/G(d)$ grows faster than $\log\log(2d)$ as $d\to\infty$. At $d=1$, $\Psi(1)=1$. The rational obstruction and construction give no uniform polylogarithmic transport or general marked-line result.

**Finite replay [theorem | unchecked | finite_test] · exec: true.** Ran the following inline control with `python3 -B -O`. It recomputes the four cofactor numerators and the two squared norm inequalities, the congruences and ordinary derivative test in I, and the order and normalization arithmetic in G. The proof that these derivatives suffice is the zero-lower-slot argument in I. No construction at tower size, exhaustive search of failures, evaluation of the unrestricted rank test in general, kernel replay or independent audit is claimed.

```python
from fractions import Fraction as F
from math import prod, gcd

def check(ok):
    if not ok:
        raise ValueError("control failed")

def det(cols):
    if not cols:
        return 1
    return sum((-1)**i*c[0]*det([x[1:] for j,x in enumerate(cols) if j != i])
               for i,c in enumerate(cols))

pr = [p for p in range(2,100) if all(p % i for i in range(2,p))]
m, y = 10**32+99, 1003
def col(p):
    u, a = [(x-1) % (p*p)+1 for x in (y,m)]
    return [1,-a,u,-u*a]
cols = [col(p) for p in pr]
C, z = cols[:4], [1,0,y,0]
b = [det(C[:i]+[z]+C[i+1:]) for i in range(4)]
check(det(C) != 0 and [sum(c[i]*t for c,t in zip(C,b)) for i in range(4)]
      == [det(C)*x for x in z])
cost2 = max(sum(x*x for x in c) for c in cols)**4
check(cost2*(1+y*y) < m*m and cost2*(1+y*y)*(1+m*m) < prod(pr)**4)
print(det(C), b)
for l,u,a in [(1,25,1),(2,5,1),(3,160,37)]:
    check((u-25) % l**2 == (a-1) % l**2 == u % 5 == 0)
    x = u//5 % 5
    t, dt = x*(x-1)//2, (2*x-1)*3
    w = 1-3*(x-2)
    val, der = (1+2*t*t*w)%5, (4*t*dt*w-6*t*t)%5
    check(a*val % 5 == 1 and der == 0)
    print(x,val,der)
for E,e in [(11,5),(11,4),(15,4)]:
    print(3*(1-F(1,e)-F(1,E))-2)
a,b,c,x,y = 5,27,32,-2,18
check(a+b == c and gcd(a,b) == 1 and y%9 == (x+y)%16 == 0)
print(a*y-b*x,F(abs(x),a)+F(abs(y),b))
```

The outputs were $-9660$ and $(11028960,-10080000,-979620,21000)$, slot/value/derivative triples $(0,1,0),(1,1,0),(2,3,0)$, margins $7/55,-1/44,1/20$ and $144,16/15$.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH [conjecture | unchecked | class] · exec: false.** Test the high terms directly on the **same** helper relation, without constructing a label selector. In the large-amplification version, reduce the columns of $E_1$ modulo $W$. Their kernel has dimension $\ge q-u-t_1$ over $\mathbb Q$ and after excluding the relevant nonzero minors. A passing unrestricted decoder must correct that many independent failures of the low part after stacking the shifted rows of H. The contact identities might force cancellations between these corrections even when individual positive-slot terms have large weight. First test an order-five contact with a moving lower slot. I's small example cautions that vanishing at all centres cannot by itself justify erasing the higher slots. A rank bound for the stacked corrections is missing.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**GAP | cheapest falsifier | escape**

- **BARRIER [implication | unchecked | class] · exec: false.** GAP | CP193's original numerical hypotheses leave no simulation prime on (1). Cheapest falsifier | At $n=0$ compare even $e^{128s}$ with the log of the rescaled EA endpoint in A. Escape | Replace the comparison, as B and H do for restricted jets. Shrinking field width alone leaves the failed inequality.
- **BARRIER [implication | unchecked | class] · exec: false.** GAP | First-slot interpolation and the bounded positive-slot extension (4) cannot provide the normalized matrix on the signed arrays. Cheapest falsifier | Contract the coefficient rows with (3), or use G's integer matrix for the small test. Escape | Supply the full-rank higher-slot correction in C and separately price its arithmetic comparison. The obstruction concerns this class of solutions, even when refitted at each prime.
- **REFUTED [counterexample | unchecked | class] · exec: false.** GAP | Arbitrarily recoding F's small-alphabet address by bounded ring-degree tests on the fixed D labels cannot supply it in every tail. Cheapest falsifier | Apply I at $\log p>H e^Y$ and sum the discarded prime weights along the target path. Escape | Use coupled slot equations outside those tests. Conversely the universal deletion of high slots fails already at $p=5$ in I. No claim about the fixed-polynomial uniform grids is needed for either direction.

**Proposed rows only for `attacks/wave-20/ACTIVE_ERRATA.md`.** These qualify attempted extensions here. They do not alter a prior audit or assert a global impossibility.

```text
| W23 W1 label jets (519e0856) | Fit first slots on actual congruent labels at the rational price | "BARRIER" [unchecked], Gate C/D zero | GAP. Under (1), cofactor (3) obstructs target normalization through (4). Volume estimate (8) handles arbitrary amplification with positive-slot weight at most JP/2. Test the cofactor before interpolation. Unrestricted higher-slot corrections remain open. | attacks/wave-23/astra63_w23_w1_label_jets.md §§1B–E,H |
| W23 W1 label jets (519e0856) | Reuse finite binary codes in the varying-prime tail | "REFUTED" [unchecked], Gate C/D zero | GAP. On the fixed D labels, even adaptive ring polynomials with l(b−1) at most D_b and at most exp(Y) tests cannot isolate the target for log p above H exp(Y). Each discarded prime power divides a small basis minor. The finite construction fixes the primes before lifting. General slot interpolation stays open. | attacks/wave-23/astra63_w23_w1_label_jets.md §§1F,I |
```

## 5. DO-NOT-REDO & KILL CRITERIA

- IF the proposed schedule retains the CP193 lower charge and CP198 dependencies, THEN compare the simulation interval with $\log2$ before choosing lifts. An empty interval ends that schedule.
- IF (2) holds and the jet reduces by (4), THEN use (3) to discard that interpolant. IF only the amplified bounds hold, THEN use (8) with all target translates.
- IF a fixed-list selector follows the tests and budget of I, THEN discard it beyond the explicit prime bound. Picking new integer lifts for each residue prime changes the quantifiers.
- IF an unrestricted decoder is proposed, THEN check the full quotient rank and the higher-slot residual before attributing any signed gain. A failed rank test at one possibly exceptional prime alone cannot decide a tail.
- IF the only new arithmetic input is G's Bézout cap, THEN require a proof of the cap independent of Row 02. Do not count normalization, finite codes or a rational-only result as the uniform degree bound.

The report digest uses UTF-8 including final LF with just its own 64 hexadecimal digits zeroed. The inline control digest includes its final LF and excludes the fences.

```yaml
completion_record:
  proved: "[implication | unchecked | class] For every n and hypothetical failure (1), the fixed D labels have dual (3) against every decoder satisfying (4) in E for all sufficiently large p. At every T at least 800 E^2 f, (8) excludes positive-slot weight at most JP/2 at the stated degree. For every H above L_n the fixed list admits the higher-degree common decoder, and the prescribed finite primes admit the low-degree one."
  open_assumptions: "Row 02 open. EA log_radical_bound and optimal_multiplier are Tier-1 inputs only in A. The finite-prime code does not cover a tail with fixed lifts. The unrestricted high-slot rank and its affordable arithmetic comparison are unresolved. Uniform polylogarithmic field cost is separate. Tier-2 remains CONDITIONAL-PREPRINT with zero credit."
  hunches: "Test the stacked higher-slot corrections on the target kernel of (8), starting at order five with a moving lower slot."
  refuted: "First-slot fitting under (2) and (4) fails. Adaptive low ring-degree digit tests in I cannot extend the finite code to a prime tail. Unconditional deletion of higher slots fails at p=5."
  do_not_redo: "Reject an empty simulation interval, a cofactor-obstructed fit and reuse of finite CRT choices as a prime tail. A Bezout cap is equivalent to the goal."
  gate_c_delta: "Gate C +0/6 anchors, +0/41 files. Gate D +0/6 anchors, +0/41 files."
  research_leverage: "MEDIUM — Explicit dependence on actual incidence data and a quantitative separation of finite coding from fixed-label decoding."
  audit_needed: "Independent review of the jet extraction and all-column volume proof in C and H, signed margins and prime budgets in D–E, and the order of quantifiers and ring-degree restriction in F and I."
  next_attack: "Bound the rank of the extracted higher-slot correction on the kernel of the projected target columns at E=11, retaining every moving lower-slot carry."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_w1_label_jets.md 1e8c394ce0effd18e813a62109e22faa55b08f137afa549cff7bd1a6904f70a6"
    verifier: "inline Python 88843712b9efc934e18014df772ccdc37576529e73266b0ec23c4095081b9ec4"
    inbox: "none"
```
