# Dihedral reciprocity and the ordinary rank of a marked quartic

Let $E$ be a cubic field. Its ordinary quadratic characters form a binary vector space $X$ of dimension $r$. A nonzero character $\omega$ marks a quartic $K_\omega$. The sign controlling its ordinary quadratic characters is the symmetrization of an arithmetic pairing on $X$. In particular,
\[
 \mathrm{rk}_2\,\mathrm{Cl}(K_\omega)=
 \begin{cases}r-1&\omega\in\mathrm{rad}(A),\\ r-2&\omega\notin\mathrm{rad}(A).\end{cases}
\]
Here $A$ is constructed below. This is a paper argument. The accompanying [exact checks](check_cubic_dihedral.py) cover specific fields and finite binary spaces.

## Local twisting classes

For any number field $F$ write $X(F)$ and $X^+(F)$ for the quadratic characters (including the identity) of the ordinary and narrow ideal class groups. By quadratic class field theory both are groups of square classes. In $X^+$ the quadratic algebra is unramified at finite places. In $X$ it also splits at the real places. A representative $a$ has even finite valuations since the square root has integral valuation in the unchanged value group. Write $(a)=\mathfrak a_a^2$. Changing $a$ by a square changes $\mathfrak a_a$ by a principal ideal. Thus $j(\chi_a)=[\mathfrak a_a]$ is a homomorphism into ordinary ideal 2-torsion.

Use multiplicative quadratic Hilbert symbols. At a finite place $v$, the unramified square classes $U_v$ annihilate the units and the nontrivial one pairs with $c$ by $(-1)^{v(c)}$. Write $\delta_a=0,1$ for the trivial and nontrivial cases. At infinity take the split classes. By the projection formula against units, local norms preserve finite unramifiedness. Thus the absolute norm of every finite-unramified class is a rational square. Even valuations leave only a possible minus sign, and $-1$ ramifies at 2.

Fix ordinary classes $a,b$ with $b$ globally nonsquare. Their Hilbert symbols are trivial everywhere, so the Hasse principle for conics and rational parametrization give $x^2-by^2=az^2$ with $xyz\ne0$. Put $B^2=b$, $\xi=x+yB$. Over $F$, adjoining $B,\sqrt a,\sqrt\xi$ gives a normal field since the other radical is $z\sqrt a/\sqrt\xi$. When $a,b$ are independent this extension is dihedral of order eight. Over $F(B)$ neither $\xi$ nor $\xi/a$ can be square by its norm. The two involutions changing respectively $B$ and $\sqrt a$ send the last radical to the other radical and to itself respectively. They commute up to the nonidentity central sign. The reciprocity identity also allows dependent classes.

For $k=F_v$ and $t\in k^\times$ use the finite étale algebra
\[
 k[B,D,Z]/(B^2-b,D^2-a,Z^2-t(x+yB)).
\]
All factors must be unramified, split at infinity. Since the first two extensions are already unramified, it suffices by base change and descent to test $t\xi$ in **every** factor of $k[B]$. This construction makes sense for a purely local $t$.

The valid $t$ form one coset $t_v U_v$. If $b=s^2$, the two entries $u=x+ys,u'=x-ys$ have product $az^2$. Either gives the coset. At real places their common sign is that of $x$. Otherwise $w/v$ is unramified quadratic. A nonsquare unramified class upstairs has norm class $b$ by projection against all base scalars. Consequently either $\xi$ or its product with this class has square norm. The square-class kernel of the norm consists of base scalars. Divide by a square root of the norm, then apply Hilbert 90 and $h/\bar h=h^2/Nh$. This proves existence. A scalar unramified upstairs was unramified downstairs by the tower law, proving uniqueness modulo $U_v$.

Almost everywhere 1 is valid by the odd unit test. For $s$ of even finite valuations the product $\Lambda(s)=\prod_v(t_v,s)_v$ is independent of coset representatives. Two choices of conic data give radicals whose ratio has square norm. The same kernel argument over $F$ changes the multipliers by one global scalar modulo squares, invisible by reciprocity.

## Local symbols, including residue characteristic two

At finite places put $\alpha=v(a)/2$, $\beta=v(b)/2$. Set the parity corrections to zero at infinity. Suppressing the subscript $v$, one has
\[
 (t,-ab)=(2x,-ab)(2,b),\qquad
 (t,a)=(2y,a)(-1)^{\delta_a\beta},\qquad
 (t,b)=(2z,b)(2,b)(-1)^{\delta_b\alpha}.
\]
For nonzero $p,q$ the Steinberg relation applied to $p/(p+q)$ gives $(p,-pq)=(p+q,-pq)$. Replacing $q$ by $-q$ gives $(p,pq)=(p-q,pq)$ when the expressions are defined.

* For $b=s^2$, take $t=u$. Apply the two identities to $u,u'$ to get $(2x,-a)$ and $(2ys,a)$. The extra factor $(s,a)$ is the stated correction. The complex symbols are trivial and the real product is the sign of $x$.
* For nonsquare $b$ and $a=d^2$, put $p=x+zd,q=x-zd$. Their product is $by^2$, and $(\xi+zd)^2=2p\xi$ permits $t=2p$. Apply the identities to $p,q$. Use $(2,-1)=1$ and $(d,b)=(-1)^\alpha$.
* If both are nonsquare, write $a=bc^2$ and $s^2=b$ upstairs. Then $\eta=\xi/(czs)$ has norm $-1$ and is a unit. Since $t\xi$ is unramified, projection and bilinearity give
\[
 (t,-1)_v=(t,\eta)_w=(\xi,\eta)_w=(\xi,-cz)_w(\xi,s)_w.
\]
The first factor is $(-1)^{v(c)+v(z)}$. Applying Steinberg to $x/\xi+ys/\xi=1$ expresses the second as $(\xi,-xy)_w(x,ys)_w$. These factors equal $(-1)^{v(x)+v(y)}$ and $(x,-b)_v=(x,-1)_v(-1)^{v(x)}$. Thus the product is $(x,-1)_v(-1)^{v(y)+v(z)+v(c)}$. Now $N(y+cz+(x/b)s)=2ycz$ has even valuation. This replaces the parity exponent by $v(2)$, giving the first identity since $-ab$ has class $-1$. Also $v(t)\equiv w(\xi)=\alpha+v(z)\equiv v(2y)+\beta\bmod 2$ since $v(c)=\alpha-\beta$. Both remaining symbols equal $(-1)^{v(t)}$. This calculation retains $v(2)$ throughout.

## Reciprocity

Multiplying the three identities cancels the two factors $(2,b)$ and gives
\[
 (t_v,-1)_v=(2x,-ab)_v(2y,a)_v(2z,b)_v(-1)^{\delta_a\beta+\delta_b\alpha}.
\]
For each fixed global symbol, reciprocity makes the product 1. The remaining two parity products evaluate the corresponding characters at the square-root ideals. Thus
\[
 \Lambda(-ab)=1,\quad \Lambda(a)=\chi_a(\mathfrak a_b),\quad
 \Lambda(b)=\chi_b(\mathfrak a_a),\qquad
 \Lambda(-1)=\chi_a(\mathfrak a_b)\chi_b(\mathfrak a_a).
\]

## The quartic and its edges

Return to a cubic $E$ and $1\ne\omega=\chi_b\in X=X(E)$. Choose $B_i^2=b_i$ over the three embeddings with product $q=\sqrt{N(b)}>0$. The norm $N$ here has degree three. Write $B_1=B$ and use the first embedding to identify $E$ with its image. Define
\[
 W=\{v\in\mathbf F_2^3:\textstyle\sum_i v_i=0\},\quad
 \theta_t=\sum_i t_i B_i,\quad K=\mathbf Q\oplus\{\theta_t:t\in E\}.
\]
The conjugates of the class of $b$ span a plane in the normal closure of $E$. Indeed it stays nonsquare there. Otherwise in the noncyclic case it represents the rational discriminant class, impossible by taking norms in odd degree. The product relation and irreducibility of the binary plane under a three-cycle give the dimension. Hence all even flips occur. The four sums for $\theta_1$ are distinct since a collision would identify two conjugates of $b$, forcing a rational square class. The zero vertex stabilizer fixes every $\theta_t$. The four sign columns including the constant are independent, so $K=\mathbf Q(\theta_1)$ has the indicated decomposition.

The embeddings $\iota_v$ insert signs $(-1)^{v_i}$. The edge $\{000,011\}$ has stabilizer fixing index 1 and $B_1$, hence field $L=E(B)$. The partition into opposite edges has field $E$. All edges are conjugate. In particular $P(f)=\iota_{000}(f)\iota_{011}(f)\in L$. Transporting a chosen embedding along each inertia orbit gives roots permuted without sign, since the relative inertia fixes $B$. Their product may be $-q$. Either parity of label vectors has a constant vector, so every prime admits an index-one place in $K$. A rational scalar finite-unramified in $K$ must therefore be a square in $\mathbf Q$. The same transport for complex conjugation fixes four vertices for real cubic signature and two for mixed signature, by positivity of $b$.

Take $\chi=\chi_a\in X^+(E)$ outside $\langle\omega\rangle$. A conic solution still exists since $b$ splits at infinity. For $n^2=N(a)$ and $d_i$ the flip away from coordinate $i$, put
\[
 \Xi_v=\prod_i(x_i+(-1)^{v_i}y_i B_i),\quad
 \Xi=\Xi_0=N(x)+qN(y)+\theta_{yN(x)/x+qxN(y)/(yb)} .
\]
The expansion uses $B_jB_k=qB_i/b_i$. Multiplying two adjacent values gives
\[
 \Xi_v\Xi_{v+d_i}=a_i\big((x_i+(-1)^{v_i}y_iB_i)z_jz_k n/a_i\big)^2 .
\]
In the first edge the root factor lies in $L$ because $z_2z_3=N(z)/z_1$. Thus $P(\Xi)$ has class $a$ there. Opposite edges give norm $N(a)^2 N(z)^4$. Scaling the conic by $t$ scales $\Xi$ by $N(t)$.

For descent take $\rho_0^2=\xi,\rho_1=z\sqrt a/\rho_0$. With characters now written in bits, $h$ fixing $E$ acts by
\[
 h\rho_e=(-1)^{\beta(h)+e\chi(h)}\rho_{e+\omega(h)}
\]
by the product relation, with $\beta$ the initial sign. For embedding extensions $\sigma_i(B)=(-1)^{u_i}B_i$, the square of $\prod_i\sigma_i(\rho_{v_i})$ is $\Xi_{v+u}$. Require $v+u\in W$. Under $g$ let $h_j=\sigma_{gj}^{-1}g\sigma_j$. The new index at $gj$ is $v_j+\omega(h_j)$ and the sign exponent is $\sum_j(\beta(h_j)+v_j\chi(h_j))$. The translation is necessary even if the chosen root system has odd parity. The transported index is fixed exactly for the stabilizer of the embedding, independently of coincidences among radical values.

If the radical tower is unramified above a prime, choose the extensions along inertia orbits. Each $h_j$ then belongs to transported relative inertia, so all three bits vanish. The embedding stabilizer in inertia fixes the square root. For ordinary $\chi$, transport along complex conjugation instead. Exchanged pairs contribute nothing, and at a fixed index the two conjugate conic factors have common sign $\mathrm{sgn}(x_i)$. Hence the sign at every real embedding of $K$ is $\prod_{i\ \mathrm{real}}\mathrm{sgn}(x_i)$.

## Normalization and the pair map

For $p$ finite let $m_p=\prod_{v\mid p}N_{E_v/\mathbf Q_p}(t_v)$ using the finite twisting classes. One signed squarefree integer $m$ belongs to every $m_pU_p$. The parities, almost all zero, determine $|m|$. At 2 the unramified classes are $1,5$ modulo squares, with quotient represented by $\pm1,\pm2$. This fixes the sign. For each $p$ independently approximate the prescribed classes above $p$ by one $t\in E^\times$. Transport for the scaled conic makes $N(t)\Xi$ unramified there. Multiplying by $m/N(t)\in U_p$ preserves this. Thus $m\Xi$ gives a finite-unramified lift and has unchanged pair class. For ordinary $\chi$, rational reciprocity and projection give
\[
 \mathrm{sgn}(m)=\prod_p(m_p,-1)_p=\prod_{v\text{ finite}}(t_v,-1)_v .
\]
The common real sign of the lift is therefore $\Lambda(-1)$.

To see uniqueness, take $f\in X^+(K)$ in square-class notation and choose roots $Y_i^2=f_i$ on the four vertices. Their product is rational by the norm property. The two transport signs on an edge multiply to the same value as those on its opposite. This defines a character on the partition stabilizer, restricting to the character of $P(f)$ on the edge stabilizer. Relative inertia over $E$ preserves the edge since $b$ is finite-unramified. When both endpoints are fixed, their signs are trivial. If exchanged, the product is the sign of the square at one endpoint and again trivial. This gives a class in $X^+(E)$, determined modulo $\langle\omega\rangle$ by restriction to $L$.

If $P(f)$ is square in $L$, transport one square root equivariantly to roots $z_{ij}$ of all edge products. The triangle product divided by the three vertex values is a sign independent of the triangle by transitivity on omitted vertices. Negate all roots if needed. A fixed $Y_1$ and $Y_j=z_{1j}/Y_1$ now give $z_{ij}=Y_iY_j$ throughout. All $Y_i$ have the same transport sign, a rational quadratic character. Dividing by its radical shows $f$ is rational modulo squares in $K$. The index-one argument removes the rational factor. The constructed lifts give surjectivity, using 1 on the identity coset. Consequently
\[
 X^+(K)\simeq X^+(E)/\langle\omega\rangle .
\]
This proves uniqueness of the lift $\psi_\chi$ and independence of the conic after normalization.

A comparison with trace-zero pairs assumes two such pairs exist. Suppose $p,q'$ and $p_0,q'_0$ have nonzero trace-zero entries, products $c^2 b,c_0^2 b$, and $p/p_0$ has class $a$. For $w_i=c_i B_i$, expansion gives
$P(\theta_c)=p_2q'_3+p_3q'_2-2w_2w_3=(p_2w_3-p_3w_2)^2/(p_2p_3)$.
The two numerator roots acquire the same sign under the edge stabilizer. Their ratio is in $L$, and $N(p/p_0)$ is square. Thus $\theta_c/\theta_{c_0}$ has pair class $a$. The triangle argument up to rationality applies to any nonzero element. It gives a rational correction modulo squares, unique by the index-one test. This supplies no general existence assertion for the pair data.

## Arithmetic sign pairing

Set $R(\chi,\omega)=\omega(j(\chi))$ on ordinary characters. Use sign 1 on the identity and on the diagonal. Elsewhere the preceding normalization and reciprocity give the common sign
\[
 S(\chi,\omega)=R(\chi,\omega)R(\omega,\chi).
\]
The formula holds also on the identity and diagonal. Changes of square representative transport the marking, with simultaneous root reversal if needed to restore the positive product. Equivariance and pair uniqueness identify the lifts. In binary coordinates, writing the matrix of $R$ in bits, $A=R+R^t$ is alternating in either cubic signature.

The full evaluation of $\mathrm{Cl}(E)[2]$ against $X$ has kernel $\mathrm{Cl}(E)[2]\cap 2\mathrm{Cl}(E)$ by duality modulo doubles. The kernel dimension is the number $r_4$ of cyclic factors of order divisible by four. Thus the pullback $R$ has rank at most $r-r_4$, with equality precisely if the image of $j$ surjects modulo the kernel. This distinction matters when unit representatives occur.

## Ordinary characters and marked counts

A positive lift has positive edge product at every real place of $L$. Conjugation fixes the two endpoints or the product is a squared complex modulus. Every real place of $E$ splits in $L$. Thus the class below is ordinary. Conversely the sign just computed tests positivity for an ordinary class. This identifies $X(K)$ with the kernel of the functional $A(-,\omega)$ on $X/\langle\omega\rangle$. The inclusion used here is $X\subseteq X^+$ on **characters**. It requires no inclusion between the corresponding ideal 2-torsion groups.

The kernel has order $2^{r-1}$ in the radical and $2^{r-2}$ outside it, proving the stated ranks since ordinary characters count ordinary ideal 2-torsion. The second case needs $r\ge2$. There are $2^{r-\mathrm{rank}(A)}-1$ nonzero radical marks, counting each marking even on conjugate fields. Splitting off a nonsingular pair repeatedly gives even alternating rank, so odd $r$ guarantees a nonzero radical mark. Every mark lies there exactly when $R$ is symmetric. If $j(X)$ consists of doubles then $R$ is trivial. For a unit mark, $j(\omega)=0$, so it is radical exactly when $\omega$ kills $j(X)$.

Outside the radical a lift exists that is negative at every real embedding. Its local Hilbert symbol against any unit is 1 at every finite place. Reciprocity therefore forces the product of real signs of that unit to be positive. Complex pairs contribute positive norms. Every unit of $K$ then has norm $+1$. No converse is required.

## A mixed cubic with a negative sign

For $g^3+14g+1=0$ the discriminant is $-11003$ and the real root is between $-1$ and 0. Use
\[
 a=g^2+12,\quad b=1-g,\quad
 x=-(2g^2+3g+15)/4,\quad y=(g^2+5)/4,\quad z=1.
\]
Direct reduction gives norms $49,16$ and $x^2-by^2=a$. Both representatives are positive. The ideal of $a$ is $(7,g-3)^2$. Above 2 the linear root gives $v(b)=4$ and unit part 1 modulo 8. At the degree-two place $b$ is a unit square modulo 8. The dyadic unit $a$ is square modulo 4, sufficient for unramifiedness by the separable equation for $(\sqrt a-g)/2$. Thus $\chi_a(\mathfrak a_b)=1$ by the even half-exponent and $\chi_b(\mathfrak a_a)=(-2/7)=-1$ by the Legendre symbol. Odd residue tests in the script also show independence.

Away from 2 and 7 the two conic factors are integral units. At $(7,g-3)$, $b$ is nonsquare and the radical has valuation one by its norm. It is a unit at the other primes above 7. At the linear dyadic place $x$ is a unit and $yB$ has valuation one. The quadratic place contributes even valuation to the rational norm. Thus $|m|=7$, and $S=-1$ with $x<0$ gives $m=7$.

For a separate change of presentation put $d=(g+1)/3,e=g-3,f=-(g+2)/7$ and use $(ad^2,be^2,fx,fy/e,fz/d)$. Transport the roots. The conic product gains $N(f)=-5/49$, so the new multiplier has class $7/N(f)=-35(7/5)^2$. Its signed squarefree value is $-35$. The real sign of $x$ changes and the normalized sign stays negative.

## Counterexamples and finite certificates

Run from the reproduction directory with Python 3.10 or later.

~~~sh
python3 -B -O fields/check_cubic_dihedral.py | diff -u fields/check_cubic_dihedral.expected.txt -
~~~

The table records $(D,u,v,w)$ for a root $t$ of $t^3+ut^2+vt+w$ and a basis $1,t,(t^2+bt+c)/k$. Integer root exclusion gives irreducibility. Integral multiplication and the index formula give an order of discriminant $D$. For every possible prime index the checker tests projective numerator classes for an integral element with that denominator using the three characteristic coefficients. A prime-square discriminant cannot drop to 1 by Minkowski. This verifies the 46 distinct real field discriminants. The first three entries carry no rank assertion.

For each of the remaining 43 fields, the checker exhibits two independent ordinary classes. All three elementary symmetric coefficients are positive, so the three real conjugates are positive by testing the characteristic polynomial at nonpositive arguments. The odd norm is square. Coprime order-two minors of the multiplication matrix make the additive quotient cyclic by Smith reduction. At each supporting rational prime this forces a single residue-degree-one prime in the ideal, since the quotient maps onto all supporting residue fields simultaneously. Its exponent is therefore even. Congruence to a square modulo 4 implies dyadic unramifiedness by the same separable equation as above. Degree-one residue maps witness nonsquareness of both elements and their product. This certifies **at least 43** fields of ordinary 2-rank at least two through 600000, defeating 32. Of these, 32 have nonsquare discriminant and 11 are cyclic. Exhaustion of the range would require a separate enumeration.

For $D=163^2,277^2$ the respective polynomials are $t^3-t^2-54t+169$ and $t^3-t^2-92t-236$. The ordinary class groups are both $C_2\times C_2$. For the upper bound, the Minkowski limit is $2\sqrt D/9$. Below it no primes ramify. Inert primes are principal. At each completely split prime the three ring maps lift uniquely to all powers, so successive zero residues measure each principal ideal exponent. The script keeps relations with smooth absolute norm and the relations for rational primes. Integer row operations give index four in the free group on these prime ideals. These generators suffice by Minkowski, and the two independent characters force equality.

In the first field take $6-t,10-t$ with norms $5^2,23^2$. In the second take $45-4t,t^2+t-5$ with norms $41^2,59^2$. Evaluating each on the other's unique supporting prime gives respectively $(-1,+1)$ and $(-1,-1)$. The alternating ranks are **2 and 0**. Hence signature and abstract ordinary group cannot determine the form.

Lastly the script enumerates every binary matrix of dimensions one through three and every nonzero mark. It checks descent to actual two-element cosets, kernel counts, even rank and the number of large kernels. The universal identities above use the mathematical argument. These finite calculations supply no distribution theorem.

<details>
<summary>Proof scope and reproducibility</summary>

### LOAD-BEARING PROVED

The local identities, reciprocity law, marked lift, arithmetic sign and ordinary rank dichotomy use the field hypotheses above. Finite checks certify the displayed counterexamples.

### CONDITIONAL TRANSFER

The trace-zero comparison assumes the specified pairs. Numerical estimates for the entire marked family would additionally require uniform bounds.

### UNEXPLORED BRIDGE

The arithmetic image of the square-root ideal map can vary at fixed abstract group. Its distribution remains open.

### NEGATIVE REGISTER

The real field count 32 and determination by the abstract group and signature both fail.

### DO-NOT-REDO

Keep both factors at 2 before multiplying. Retain the positive root convention, actual vertex labels and mark multiplicity.

~~~yaml
completion_record:
  version: 2
  proved: "Reciprocity and the marked rank dichotomy. The finite certificates give 43 distinct witnesses."
  open_assumptions: "Trace-zero pair data for that comparison. An exhaustive count requires a separate enumeration."
  hunches: "No distribution hypothesis used."
  refuted: "The count 32 and abstract group determination."
  do_not_redo: "Preserve the marked character quotient and the dyadic correction."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "The radical determines both index losses."
  audit_needed: "The general implications use paper arguments. The program checks finite instances only."
  next_attack: "Control the image of the ideal map on a moving family."
  deliverables_sha256:
    check_cubic_dihedral.py: "50011af7797fb3cb12d9842ffd792aa7028fd1e04af93fc2b4ba49a9850299d6"
    check_cubic_dihedral.expected.txt: "51ca021c865cd075458015ec79d1db01a0a680e235eb7de7450ab940bbd86732"
~~~

</details>
