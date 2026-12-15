# Wall 2 | Rule 11 delta dossier for CP-W2-158–182 and OBS-W2-SIGN rev 2

**One lineage [unchecked] throughout. Zero two-family credit.** Gate C/D unchanged. Rows 04 and 10 remain open.
Initial `git rev-parse HEAD` and audit pin are `d9af9895869de2c51bef20b55886f6df2da89a87`. Companion is `attacks/wave-23/preaudit_cp_w2_097_104_and_143_157.md`.
During drafting HEAD advanced to `5d0b52142b3410f8bac973b2a8c24449016862df`. The scoped scripts, CPs, ledger, obstruction and scanner matched the pin. The errata change appended rows after 404. The cited rows were byte-identical.
Here 182:70 means `CP-W2-182.md` line 70 under `attacks/persistent/astra63_phase2_unified_lab/`. V182 denotes `scripts/verify_cp_w2_182.py` there. All raw files remain available.
**Blind distribution** — release only the neutral material above the freeze marker for the first pass. Withhold the companion's findings and the rest of this file until the referee freezes an independent assessment.

## Neutral statement and evidence

### Exact pruning map and theorem DAG

Each arrow lists **all direct raw claim prerequisites** of its left side, expanding intervals inclusively. Numbers abbreviate CP-W2. W in the arrows denotes CLM-W21-E4R1-004. Reference edges are retained even where the proof below can be shortened.
- 158 ← 147,150,154,157. 159 ← 154. 160 ← 149,157–159. 161 ← 152,158,160. 162 ← 149,152,157–161.
- 163 ← 147,157. 164 ← 163. 165 ← 035,152,159,161,163,164. 166 ← 162,163. 167 ← 158–160,163,166.
- 168 ← 159,163,165. 169 ← 072,152,165,168. 170 ← 148,157,163,165–169. 171 ← 163,165,167,169,170.
- 172 ← 163–165,167–171. 173 ← 160–162,166,167,170–172. 174 ← 034,035,096,105,119,121,125,133,147–173.
- 175 ← 147,149,153,157,162,163,167,173,174. 176 ← 149,175. 177 ← 147,157,163,175. 178 ← 149,167,176,177.
- 179 ← 147,157,159,163,175. 180 ← 147,149,157–159,179. 181 ← 102–104,144–146.
- 182 ← 034,035,045,074,105,119,125,147,149,152–157,162,167,173,175–180,W.
- Repair branches are 103 ← 102, 144 ← 105,108,122,143, 145 ← 105,108,122,143,144 and 146 ← 105,144,145.

**Pruning for the endpoint.** Inherit only the relevant statements from the ledger's previously audited 034,035,045,074,096,105,108,119,121,122,125,128,133 and 072 (three families). Keep their hypotheses. This is separate from baseline eligibility. Treat 102–104 and 143–157 as pending inputs from the paired review.
- Keep 147's literal increments, 148(1) on squares and **157(1) throughout in place of 148(2)**, 149's whole transform, 150,152–155 and the companion's 156(2) for comparison. The older small-kernel estimate via 151 is needed only for that comparison.
- Keep 158–173 through the first line of 173(1) for the large square part. Retain 173's second line and 174 as a separate weaker endpoint. In 175 take (1),(3) on the whole sum. The application back to 174 and projected (2) are dispensable here.
- Keep 175–178 for the dual, 178–180 for the original shifts and small discriminants, 045 and 074's fixed-level mixing for rigidity, 035 for reflection, W(a,b) untwisted only. 034 is an alternative transfer. 119,125 enter the predictor, 121,133 the comparisons.
- Separate 103/104 and 144–146/181 from the asymptotic proof. The latter four finite cards are `exec: true`. The covariance application and remaining new paper claims are `exec: false`. All 158–182 are raw, unregistered cards at this pin. None has prior ledger certification.

### Arithmetic chain with local notation

Put $Q=1762$, $N=Q^2$, $L=\log X$, $H=\exp(L^{1/4})$, $n=uv$, $d\mid Q$, $\sigma=\pm1$, $D=Nk^2-4\sigma d^2n$, $\mathrm e(t)=\exp(2\pi i t)$, $\mathrm e_m(t)=\mathrm e(t/m)$.
On boxes $u\sim U,v\sim V$ write $T=\sqrt{UV}\le Y$, $|k|\le Y$. In the estimates below suppress fixed powers of logs, denote $\exp(-cL^{1/3})$ by $\mathcal E$ with $c>0$ allowed to decrease, and use local scale letters within each block. Gcd pairs such as $(e,q)$ denote the greatest common divisor.
For $D=t z^2\ne0$, take $z>0$, $t$ signed squarefree, $t\ne1$. The true arrays and the fifth Adams control have $|a_n|\le\tau(n)$. For them 152(1) saves $\exp(-c\log^{1/3}T)$ against $\tau(c')T$ on subintervals at scale $T$, coefficient $a_{c'j}$, polynomial cofactor and sieve, any class modulo $q\le\exp(\log^{1/3}T)$, with optional $\prod_{p\mid c'j}p/(p+1)$ and bounded variation.

1. **158–160.** Expand $\sum_{(m,Qn)=1}w_2(m/X)B_m(D,k)/m$ in independent squarefree flags $a\mid n,b\mid k$ including overlap, $w_2(y)=w(y)/y^2$. For $p^i\Vert z$ the added local term is $-1_{p\mid t}(1-1/p)p^i x^{2i+2}$.
   For $|t|\sim S,z\sim Z$ the norm $\|\tau(z)^J M_{a,b}(tz^2)\|_2\ll\tau(ab)^C\sqrt{XSZ}/(\sqrt a\,b)$ for fixed $J$. Use the common short character moment $(SH'+H'^3)\log^3(2H')$ at length $H'$.
   Write $\alpha=j/q+\beta$, reduced $q\le Y$, $|\beta|\le2/(qY)$, $q\sim P$, $q(1+Y^2|\beta|)\sim W$. Quadratic interval sums over $b\mid k$ with any linear phase cost $Y\log(2Y)/\sqrt W$.
   Folding the Fourier coefficients of the product of $C(\alpha)$ and that sum at $tz^2$ costs in squared norm $\ll P^\eta\|C\|_2^2(Y^2\sqrt{\min(G,2P)}/(ZW)+ZP)$ for $(q,z^2)\le G$. With common support and $0<|tz^2|\ll Y^2$ one can use $Y^{2+\eta}\|C\|_2^2/W$.
   With $C=\sum_{a\mid uv}c_{uv}\mathrm e(-4\sigma d^2uv\alpha)$, $|c_{uv}|\le\tau(uv)$ and normalization $1/(X^2T)$ the resulting bound is
   $Y\sqrt S X^{-3/2}\min\{P^\eta(P^{1/4}/\sqrt W+\sqrt{P/S}),\,Y^\eta\sqrt{Z/W}\}$ for $SZ^2\ll_Q Y^2$.
2. **161–162.** For $Y\le X^{1.01},S\le X^{1.1}$ split at $W=X^{4/5}$ with $\eta=1/200$. Above $W_0=\exp(\theta L^{1/3})$ gain $W_0^{-1/5}$ plus $X^{-1/25}$. Below it take $u=(a/(a,v))j$ in the longer variable, $a\le X^{1/4}$, $T\ge X^{4/5}$, paying $W_0^2$ against 152. Total $\ll X^{-1/30}+Y\sqrt S X^{-3/2}\mathcal E$.
   On 162's enlarged boxes $Y\le X^{1.004},S\le X^{1.506}$ the free scale is $\ge X^{.45}$ at $T\ge X^{.7}$. High exponent $1.004(1.505)+1.506/4-1.9=-.01248$, final power $-1/120$. With small $\rho,\rho'>0$ exclude $|t|\le Xe^{\rho L^{1/3}}$ or $uv\le X^{3/2}e^{\rho L^{1/3}}$, also $z\ge\sqrt X e^{-\rho'L^{1/3}}$, at cost $\mathcal E$ after grouping by discriminant.
3. **163–165.** Write $\rho(l)=\varphi(l)/l$, $R_v(D)=\#\{s\bmod v:s^2=D\bmod v\}$, $\Delta_l=\prod_{p^i\Vert l}(R_{p^i}-R_{p^{i-1}})$. Then $B_m/m=\sum_{m=el,(e,l)=(e,k)=1}\mu^2(e)\rho(l)\Delta_l/e$.
   On $r^2\mid D$ the Fourier modes are $j/(r^2l)$ with $(j,l)=1$, $m=ec^2l$, $c\mid r$, $(l,r/c)=(e,cl)=(e,k)=1$. Weight $\mu^2(e)c F_c(l)\epsilon_l(\frac{-j}{l})/(er^2\sqrt l)$, $F_c(l)=\rho(c^2l)\prod_{p\mid c,p\nmid l}(1-1/p)$ and $\epsilon_l=1,i$ at $l=1,3\bmod4$.
   For $h=qj-ar^2l\ne0$, $g=(q,r^2)$ and odd squarefree part $b$ of $|h|$, average $l$ with period $8q|h|$ retaining $(l,eQ(r/c)n)=1$. The mean requires $g\mid h,b\mid q$, size $\ll\tau(qh)^C g/q$ with symbol $(\frac{a}{q_{\rm odd}b})$ times a function modulo $(8,q)$.
   Normalize the quadratic shift over all $[q,e]$ residues, imposing $(k,e)=1$ inside. Summing the numerator cancels the odd $q$ symbol and gives bounded multiples of $\sqrt{b/q}\,l'1_{l'\mid m'}\chi(m'/l')$, $l'\mid q$, $m'=-4\sigma d^2 n$, primitive real conductor $f\mid q$, $f\le8Qb(e,q)$.
4. **166–169.** Put $\delta=10^{-4},\ \Pi=X^{32\delta},\ Z_*=X^{1/2-\delta}$. Decompose $\mu*\xi$ for $\xi$ supported on $z\ge Z_*$ into adjacent blocks $[R,4R)$ and a tail under 162. Transport cumulative divisor sums via $hp$ with $h\le\Pi$ and $p>\Pi$ prime. Each balanced block satisfies $\sum_{r:d\mid r}\lambda_r=0$ for every $d\le\Pi$, annihilating the projected origin for every function of $(q,r^2)$.
   For $Z_*\le R\le\sqrt X$, $Y\le X^{1+2\delta}$, $1\le A=Y^2/(XR^2)\le X^{6\delta}$ take $E=\exp(L^{1/3}), J=\min(\Pi,AEg^2)$, $q\le J$. Bumps have inner width $J/(qY^2)$, outer twice this. Complement at $W<\Pi/2$ forces $g\le\sqrt{2W/(AE)}$. The complementary nonsquares cost $(Y/X)(E^{-1/2}+X^{-2\delta})$ up to logs.
   Offset and square variations cost $Y/\sqrt{1+|\omega|}$ and $L/r$. Averaging $g/q$ in $r$ costs $s(q)/q$ where $s(q)^2$ is the largest square divisor.
   For $q\le X^{1/10}$ use $\mathcal H(q)=X^{-1/100}+\max_{f\mid q,\chi\ {\rm real\ primitive}}\sup_{X^{2/5}\le D'\le X^4,I\subset[D',2D']}|\sum_{j\in I}a_j\chi(j)|/D'$. The primitive large sieve at lengths $\ge X^{2/5}$ bounds the summed squared suprema by log powers. Use 152 below $f=e^{\theta L^{1/3}}$, Cauchy above, $s(f)\le2$. Both $\tau(q)^C$-weighted sums with $s(q)/q$ or averaged $g/q$ cost $\mathcal E$.
5. **170–174.** For actual coefficients and $T\ge X^{7/10}$ subtract projected $D=r^2y^2$ once per $y>0$ at cost $X^{-1/20}+(T/X)\mathcal E$. The full projection at $h=0$ has $l=q/g,j=ar^2/g$ and costs $X^{-1/2}+(TY/X^2)\mathcal E$.
   Else $|h|\ll J/(Aec^2)$, $h=\pm2^i b v^2$, $i=0,1$. Summing $\sqrt b/\sqrt{1+Aec^2|h|/q}$ costs $\sqrt q/(\sqrt{Ae}\,c)$ up to log and divisor powers. This leaves $e^{-2}$ and $TY/(X^{3/2}R\sqrt A)=T/X$. Total $X^{-1/2}+(T/X)\mathcal E$.
   Write $\mathcal N$ for nonsquares including negatives. Recombine $\mathcal P_{\mathcal N}(1-\Phi)+\mathcal P_{\mathbb Z}(\Phi)-\mathcal P_{\{0\}}(\Phi)-\mathcal P_{\mathcal S_+}(\Phi)$. Thus $\sum_{z\ge Z_*}\tau(z)^J|\sum_t C_x(t,z)|\ll\mathcal E$ for the entire cut cross at each $t,z$ and any fixed $J$.
   Only then at $z<Z_*$ exclude $|t|\le X^{1+\nu}$, $\nu=1/80000$, cost $X^{-\nu/20}$ after grouping by $t,z$. At $W=X^{3\nu}$ the two margins are $-\nu/10$ and $7\nu-\delta=-\nu$. Endpoint 174 orders split, large $z$, moderate $t$, then short $n$ from 162.
6. **175–178.** On the complete $k$ sum, Poisson and $\sum_{d\mid(h,Q)}\mu(d)$ give $h\ge1,(h,Q)=1$, factor $\mu^2(e)\rho(l)c_e(h)/e$ times $\sum_{a\bmod l}^\times\mathrm e_l(an+\sigma h^2\overline{aNe^2})$, with $c_e$ the Ramanujan sum, $m=el,(e,l)=1,(n,mQ)=1$. For the projected variant $q=v_0l,\ v_0\mid r^2,(r^2/v_0,l)=1$, period $[q,e]$.
   Keeping the $h$ sum signed, the $e>E$, $h>J_0$ and $n\le X^2/R^2$ tails cost respectively $E^{-1},J_0^{-1/2},R^{-1/2}$ up to logs for $1\le E,J_0,R\le X$. The double transform of $1_{(n,m)=1}B_m/m$ divided by $m$ has two unit axes and the weight in (3) below. Its column Gram is $m\rho(m)^2\sum_{l\mid(m,h^2-h'^2)}\mu(m/l)\varphi(l)/\varphi(m)$.
   Arbitrary $K\le X$ shifts per $m$, all $|k|>Y\ge X$ and $\mathcal M$ selected full fractions cost $H^C\sqrt{K/X}$, $H^C(X/Y)^2$ and $L^C\sqrt{\mathcal M}/X$ respectively.
7. **179–180.** For $1\le S\le X^2,\ X\le Y\le X^2$, use a bounded-variation weight on $[-S,S]$ and $P=X^{1/2}S^{1/4}/(20(1+C))$. At reduced $q\le P$, width $P/(qY^2)$, the sum over all marks $b\mid m$ of the integrated squared norm of the shift times root polynomial is $\ll L^C(X^3P+S^2)$. Normalized cost $\sqrt{P/X}+S/X^2$ up to logs.
   High nonsquares give $Y\sqrt{XS}/(X^2\sqrt P)$, high squares including zero $YS^{1/4}/(X\sqrt P)$. Thus the box costs $L^C(Y/X)(S/X^2)^{1/8}$ and the restored Fourier sum $H^C(S/X^2)^{1/8}$.
8. **181.** Separate finite and window hypotheses are tested below. **182** takes the following two routes from the same complete cross.

### Endpoint to referee | 182(1)–(10)

[equivalence | unchecked | instance] Either genuine real doublet under 105's G and P, good unit roots of product one, bad multiples zero, even parity. Fix a nonempty compact interval $I\subset(0,\infty)$, allowing a point, and smooth $w\ge0$ supported on $[c,C]\subset(0,\infty)$ with $w\ge1$ on $[1/2,1]$.
Let $W_0=\int w(y)dy/y$, $b_a=\pi R_{aa}(1)\mathfrak A_{aa}(1)W_0>0$ with 155's primitive omissions. Put $R=\exp(\lambda L^{1/3})$ for sufficiently small fixed $\lambda>0$, $S=X^2/R^2$. With a smooth even $0\le\chi\le1$ equal to one through 1 and zero from 2 in absolute argument, take $A=1-\chi(n/S), B=(1-\chi(kR/X))\chi(k/(XR)), C_0=1-\chi(D/S)$.
Set $f(y)=4\sqrt{x/Q}K_0(2\pi xy/Q)\kappa(Hy)\kappa(H/y)$, $\kappa$ smooth zero below 1 and one above 2, $g=f_{1/x}$, $F(y)=f(y\sqrt{u/v})g(y\sqrt{v/u})$ on $y>0$ and zero elsewhere, $\widehat F(\xi)=\int F(y)\mathrm e(-y\xi)dy$. Both outer sums run over $u,v\le CXH,(uv,Q)=1$, including common factors.
$$
 \mathcal K_x(X)=\tfrac12\sum_{u,v}\frac{a_n A}{\sqrt n}
 \sum_{d\mid Q}\frac{\mu(d)}d\sum_{\sigma=\pm1}\sum_k' BC_0\widehat F(k/(d\sqrt n))
 \sum_{(m,Qn)=1}\frac{w(m/X)}{m^3} B_m(D,k). \tag{1}
$$
The prime requires the above nonsquare $D=tz^2$ and $1\le z<Z_*$. This gives
$$
 n>S,\quad X/R<|k|<2XR,\quad |D|>S,\quad |t|>X^{1+1/5000}/R^2. \tag{2}
$$
For $a\in U(m)=(\mathbb Z/m)^\times$ let $W_m^\sigma(a,h)=\prod_{v'=p^i\Vert m}[(1-1/p)\mathrm e_{v'}(\sigma h^2\overline{aN(m/v')})+1_{i=1}/p]$.
Keep $a\in\Omega_m^\sigma$ when each of $a,\sigma\overline{aN},-a\overline{4\sigma d^2}$ for all $d\mid Q$, divided by $m$, has circle distance $>R/(qX)$ from every reduced $j/q$ with $q\le\Pi$.
$$
 \mathcal V_x(X)=\tfrac12\sum_{u,v} a_n A\sum_{\sigma=\pm1}\sum_{(m,Q)=1}
 \frac{w(m/X)}{m^3}\sum_{1\le h\le R,\ (h,mQ)=1} f(hu/m)g(hv/m)
 \sum_{a\in\Omega_m^\sigma} W_m^\sigma(a,h)\mathrm e_m(an). \tag{3}
$$
For even primitive $\psi\bmod m$, use $U_m(x)=4\sqrt{x/(Qm)}\sum_{i\ge1}a_i\psi(i)K_0(2\pi i x/(Qm))$ with integer index $i$, $W_\psi=\psi(N)\tau(\psi)^2/m$ with positive Gauss phase. For $\epsilon=\pm1$ write $\Delta_\psi=U_m(x)-\epsilon W_\psi\overline{U_m(1/x)}$.
For either real scalar $\mathcal P=\mathcal K,\mathcal V$ and every fixed $D_1>0$, uniformly on $I$ the proposed conclusions are
$$
 D_X^\epsilon(x)=\sum_{(m,Q)=1}\frac{w(m/X)}{m^2}\sum_\psi^{*,+}|\Delta_\psi|^2
 =2b_a-2\epsilon\Re\mathcal P_x(X)+O_{D_1}(L^{-D_1}), \tag{4}
$$
$$
 -b_a<\liminf_X\inf_{x\in I}\Re\mathcal P_x(X)
 \le\limsup_X\sup_{x\in I}|\mathcal P_x(X)|\le b_a. \tag{5}
$$
Right equality is claimed equivalent to the level $N$ and positive Fricke laws, also to attainment of 156(3) at one $T>0$. The benchmark is $(8/3)Tb_a$ for the $4^{-j}$-weighted sum of the integrals at $X/2^j\ge3$ over $|\log x|\le T$. A single $x=6/5$ and one $w$ suffice as a premise. The laws are $P(\gamma z)=P(z)$ for every $\gamma\in\Gamma_0(N)$ and $P(w_Nz)=P(z)$.

Let $P(u+iy)=\sqrt y\sum_{n\ge1}a_nK_0(2\pi ny)\cos(2\pi nu)$ and $s=-\overline{Nr}\bmod m$. Take $E_m(r)=P(r/m+ix/(Qm))-\epsilon P(s/m+i/(Qmx))$. With counting measure on units the proposed comparison is
$$
 \|\operatorname{proj}_{\rm prim}E_m\|^2=\frac{m}{16\varphi(m)}\sum_\psi^{*,+}|\Delta_\psi|^2,\qquad
 \|E_m\|^2\le\tfrac1{16}\sum_\psi^{*,+}|\Delta_\psi|^2+O(m\sum_{p\mid m}1/p). \tag{6–7}
$$
For $p_0$ fixed use $M=N\prod_{p\le p_0,p\nmid N}p$, $A_M=(6/\pi^2)\prod_{p\mid M}(1+1/p)^{-1}$, $\eta=p_0^{-1/3}$, $Z=QX/x$, $\rho=\log(m/Z)$. Take a smooth probability bump $\Phi$ of height $O(1/\eta)$ within $\eta$ of $\log(x/Q)$. In $E'_m$ use heights $1/Z,Z/(Nm^2)$.
Along a sequence with $D_X^\epsilon(x)\to0$ the proposed successive steps are
$$
 \limsup_X A_M^{-1}\sum_{(m,M)=1}\Phi(\rho)m^{-2}\|E'_m\|^2\ll p_0^{-1/6}, \tag{8}
$$
$$
 d_0-\int\Phi(\rho)\Re\langle\epsilon\mathcal W f_{2\rho+\log N},\Pi_M R_{S_0}f_0\rangle\,d\rho=O(p_0^{-1/12}), \tag{9}
$$
$$
 R_{S_0}f_0=\Pi_\infty R_{S_0}f_0=\epsilon\mathcal W f_{2\log x},\qquad\|f_0\|^2=d_0. \tag{10}
$$
Here $h_\pm(t)=e^{t/2}K_0(2\pi e^t)/2$, $d_0=R_{aa}(1)\|h\|^2$, $f_v=R_{a_v}J(h(\cdot-v))$ for 045's common weak map. $R$ is right translation, $a_v z=e^v z$, $S_0z=-1/z$, $\mathcal W$ left substitution by $w_Nz=-1/(Nz)$ and $\Pi_M$ the $\Gamma_0(M)$ projection.

### Replay evidence and five first attacks

On the designated AWS worker, fresh `local-replay`, Python 3.12.3 and GP. Replay `python3 -B -O -u verify_cp_w2_NNN.py` for 103 and 158–182, 144 with `--emit residues.json` from scratch via 105, then 145 and 146 each with `residues.json`. V181 overlaps both sets and ran once. Logs are `run-<n>.out` and `replay.status`.
All 29 distinct requested scripts exited 0 with PASS. Optimization level 1, no AST `assert` or `__debug__` dependencies. The 29 report self-seals and verifier digests match. The sorted SHA-256 manifest of the 29 plus V105 matches the staged input. The YAML records its digest.
Digit stream SHA-256 `cd9a1d8c9a326d89c9f8df700bd6d6d55386a430f72acfd354080aeede5b01ba` (16,342 digits), residue payload `340395a51ddbd1c19935aa9e078372d87f8e7e7059aa50368021f74ad355a29b`.

1. **158–173** — derive both selectors, the odd terminal loss, the $2$-part of the offset, the $g^2$ width and the order of absolute values. Which rectangular estimates survive three new cutoffs?
2. **175–180 → 182:68–86** — compare at each complete dual shift, then after a numerator mask. Check a nonunit product and the zero and split multiplicities separately.
3. **182:90–149** — derive (6) including conjugation and both types of fiber. Justify a common weak map, the fixed-level cross and the two limits in (8)–(10).
4. **182:154–180** — try a vector of higher level, a nonconstant height orbit or negative Fricke sign. Recover the bad factors and check the reverse dyadic implication.
5. **103:8–25, 144–146, 181 and sign inputs** — test moving windows and subgrid positives independently. Trace the field and sign assumptions to individual propositions before choosing a baseline.

---

**FREEZE MARKER — release the following assessment only after the blind first pass is frozen.**

## 1. LOAD-BEARING PROVED

No newly certified premise. **EXACT-COMPUTED** [theorem | unchecked | finite_test] `exec: true`. These are reproducible finite results within one lineage.

- **V144:123–183,197–216.** At $S_0=2^{224}$ the square upper endpoint $h$ satisfies $(h-1)S_0<H_0^2\le hS_0$ for input $H_0$. Both square and mesh products now check exact floors and ceilings. At $(m,x,j)=(25,5/6,336)$ exponent $(528,529)$ gives $[0,1]/S_0$. Stopping at a zero lower iterate preserves its lower sum.
- For $N_0=180000$ put $p_*=N_0(2^{80}+3)/S_0<2^{-126}$. The checked budget is $2N_0\lceil\sqrt{N_0}\rceil[(673/42)p_*+400/(2.718^{126}-1)+2.718^{-400}/400]<2^{-60}$. This uses the actual trapezoidal mass, a ceiling and both omitted errors.
- **V145:84–97,160–215.** Four endpoint products at $G_0=2^{144}$ include $[1,1]^2\mapsto[0,1]$ in grid units. Set $a=6.28318x/(Q_0m)$ with $(Q_0,N_0)=(1762,180000)$ or $(16,12000)$ for the cubic. Integrating $850+16v+v^2/N_0$ against $ae^{-av}$ supplies the tail polynomial.
- Independently compared every radius at both heights on odd $5\le m\le25$ with the upward grid rounding of $2^{-60}+(850+16/a+2/(N_0a^2))(500/1359)^{\min(65,\lfloor N_0a\rfloor)}/3$. At $25,5/6$ for A, $N_0a=21.3956186\ldots$, radius before rounding $0.00003451085877427888\ldots$. Both coordinates widen by the full aggregate error.
- At $x=6/5$, all 52 primitive even twists have energy $E=x^2|A|^2+|B|^2>4$ for the two residue sums at reciprocal heights. Pool $D/E$ or divide pooled $D$ by pooled $E$, with $D=|xA-W\bar B|^2$. Both genuine arrays and the cubic have each loss $<10^{-11}$ and both $m^{-2}$ pooled losses $<10^{-13}$. In millionths the ordinary and energy-weighted pools for V are $(790418,790420)$ and $(399690,399691)$. Both prefix controls have ordinary loss $>.75$.
- **V146:94–116.** For both signs all proper-divisor boxes at 9 contain zero with endpoints strictly inside $\pm2^{28}$ grid units. Independent extrema over them lie in $[-97,99]$. At 15, unit 2 checks the signed CRT formula with coefficients $8,-4,-2,1$ over 30. In millionths top sums A/B lie in $(1009421,1009425)/(1047752,1047757)$, corrected in $(999998,1000002)/(999997,1000003)$.
- **V181:39–60.** The injected upper-square, mesh, underflow, product, tail, radius and two previously unchecked endpoint faults fail at their named guards. The interval and execution-flag repairs are discharged at this pin. V145 and V146 share quadrature and primes.
- **V182:59–226.** Exact cyclotomic equality for the signed integer Hecke model through 35 at $m=9,15,25,35,45$. The unhalved direct cosine paired with $\varphi(m)$ times the primitive inverse projection equals twice the full two-sign sum using $mW_m^\sigma$. Nonzero required. At 15 the single numerator spoils a nonunit cancellation. Reversed lower translation and omitted upper adjustment fail separately.
- Extended the equality in memory to $m=3,5,7,9,11,15,21,25,27,33$. Only 3 gives zero, as expected with no even primitive row. Checked distinct missing points in inverse fibers for $m=3,5,7,9,15,21,25,27,35,45$. At 3 the unit cosine sum is $-1$, completing with the missing value 1 gives zero. At 9 the lifts $1,4,7$ are all units.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**Disposition [unchecked].** The paper repairs address the companion's two specific objections. I found no fatal implication failure in 158–182 under the stated inputs. The verifier quality gate fails in Bucket 4. Neither the finite evidence nor the strict negative gap gives a positive signed lower bound.

### Repair of 103 and stress tests of the chain

- **103:8–25,48–68 and 181:21–28.** For fixed bounded labels require $\sum_{p\le y}c_pc_p^*\log p=Gy+o(y)$. For uniformly bounded moving labels require (W) for **each fixed** $r,t$, uniformly in $j$ on the deterministic probability support, $\max\lambda_j\to0,\ J_0/\log L\to\infty,\ J_1=o(L)$.
- For $h=j+r,j+t$ let $b_{L,h,p}=-1_{|\log p-h/2|\le h^\rho}c_L(p,1)\log p\,p^{-ia}\widehat g(\log p-h/2)/(2\pi\sqrt{hp})$. Then $\sum_p b_{L,j+r,p}b_{L,j+t,p}^*\to G\int g^2(x)e^{-i(t-r)x/2}dx/(4\pi)$ in operator norm. No rate uniform in growing shifts is invoked.
- Products at fixed degree have length $\exp(O(J_1))<e^L$. Deleting primes of $m$ costs $O(Le^{-J_0/4})$, repeated pairs cost two sup norms, cross-position terms decay as $(1+|j-k|)^{-2}$. Hence variance $O(\max\lambda_j)+o(1)$ before restricting nonnegative errors to primitive rows. This supports the circular Gaussian empirical law for fixed shifts and polynomial-growth continuous tests under 102.
- In 104:58,68 take $U=\Delta/\log L$ for $L^\delta\le\Delta\le L$ with fixed $0<\delta<1$. The shifted windows stay on the same side of $U$ on $[\lceil\log^2 L\rceil,U]$, $[4U,L/\log(L/U)]$ and $[R,2R]$ with $U=o(R),R=o(L)$. The zero contrast uses direct cancellation. This discharges the quantifier objection on paper, subject to 102 and the fixed matrix input.
- **158–169.** With $a'=a/(a,b)$ the local cost $\sqrt{(a',z)}/(\sqrt{a'}b^{3/2})$ is at most $\sqrt{(a,z)}/(\sqrt a b)$. The divisor average absorbs the remaining gcd. In 167:57–77 the replacement $G_0^{3/2}$ in squared norm gives $\sqrt A G_0^{3/4}/\sqrt W\ll E^{-1/2}$ since a nonempty low piece has $W\ge AE/2$. At a center in 171, reducing $j/(r^2l)$ fixes $l=q/(q,r^2)$ even for $q=1$.
- In 169:48–84 the cofactor polynomial $a_{p^j}-a_{p^{j-1}}x$ permits zero constant term. Convolution beyond $X^{1/10}$ saves $X^{-1/40+o(1)}$ via the $3/4$ norm. In 172:62–94 the replacement errors cost $(T/X^2)X^{3\delta+o(1)}\Pi^{10}\ll X^{-1/2}$ before using the character average. An added $(r,m)=1$ condition would break 166's zero cancellation.
- **176:47–83 and 179:49–87.** The quadratic collision count uses at most $\tau(l)(h,l)$ rows per full period and pays $1+J/l$ on a length-$J$ block. In 179 the coincident peak requires $l=q$. Off zero, $jq-al\bmod ql$ takes each multiple of $(q,l)$ that many times. Integrate the product of the common-offset maximum $X^{3/2}+S/\sqrt q$ and sum $qX^{3/2}+S\sqrt q$ against the $1/q$ cost up to logs. This retains marks on both $e$ and $l$.

### Hostile reading of 182

- **(1)–(4), lines 68–86.** Start twice from 149 before any $D$ selection, cost $O(L^4H^{-1/2})$, with each direct term $b_a$ by 154–155. Removing $1-A$ via 175(3),176(2) uses $R/\sqrt2$ and costs $L^C R^{-1/2}$. This product selection is independent of $m$.
- For (3), the complete transforms agree at fixed $h$ after the $d\mid(h,Q)$ sum. Shifts nonunit at $m$ cancel only on recombination. Remove $h>R$ **before** masking at cost $L^CR^{-1/2}$. Each numerator map permutes units, so spacing $\gg X^{-2}$ removes $O_Q(\Pi^2+RX\Pi)$ pairs. The 178 cost is $L^C\sqrt{\Pi^2+RX\Pi}/X$. No new $(n,m)=1$ sieve. The outer widths fit since $2\Pi/Y^2<R/X$ for $Y\ge X^{.7}$ eventually.
- For (1), insert $B$ with 178 at $H^C(R^{-1/2}+R^{-2})$, then $C_0$ by 180(6) at $2S$, cost $H^C R^{-1/4}$ since $B$ has bounded variation. In 153 retain $d$ separately, $ab=uv,k=\pm d(a+\sigma b)/Q$, $D=d^2(a-\sigma b)^2$. Ordered weight $1/2$ implements density one at positive squares and half at zero. Zero now has cutoff weight zero. Subdivide at the quadratic turning point to preserve bounded variation.
- At 173:23–42 use all $t$ first. Intersecting boxes satisfy $X/(2R)<T\le CXH$, $Y\ll XR$, $|k|/T\ll R^2$. Balance on initial rectangles gives $X^{-1/20}+L^C(Y/X+T/X+TY/X^2)\mathcal E$. Use the enlarged 162 estimate for the tail, terminal transport and $Y^2<XR_0^2$ blocks at divisor scale $R_0$.
- In scaled coordinates each differentiated cutoff argument costs $O_Q(R^4)$ since $H\le R$. At most three factors occur in a mixed derivative, including all faces. Charge $R^{12}H^{O(1)}$ and choose $\lambda$ last to absorb this and the preceding fixed powers of $R$. Only now use $S/Z_*^2=X^{1+1/5000}/R^2$. The two restricted expressions agree to the stated error as scalars. There is no termwise identification. Reality follows from $k\leftrightarrow-k$ and $a\leftrightarrow-a$.
- **(6)–(7), lines 90–123.** The even transforms have factors $\tau(\bar\psi)/4$ and $\psi(N)\tau(\psi)/4$ on the conjugate opposite wave, ratio $W_\psi$. Counting Parseval gives $m/(16\varphi(m))$. The imprimitive span is a union of character sets, so summing projection energies over $p\mid m$ overcounts benignly.
- Complete the fibers separately in each wave's own coordinate. The average over all $p$ lifts keeps $p\mid n$. For $p\parallel m$ subtract the unique nonunit value **from the sum** and divide by $p-1$. Its energy is at most $(p-1)^{-1}\sum_{r\bmod m}|P|^2$ by distinctness. For $p^2\mid m$ divide by $p$ without subtraction.
- $a_{pj}=a_pa_j-a_{j/p}$ gives $\sum_{n\le Z',p\mid n}|a_n|^2\ll Z'/p$. Residue Parseval costs multiplicity $\le1+2Z'/m$ on dyads and Bessel decay makes the square roots summable. Thus $O(m/p)$ per prime, $O(m)$ unrestricted, also for the first log derivative. The excess in (6) is $1-\varphi(m)/m$ times projection energy. The derivative bound gives uniform Lipschitz control of $\sqrt{D_X^\epsilon}$, allowing a moving height to be frozen.
- **(8)–(10), lines 125–150.** First fix $p_0$. The log shifts are opposite and at most $\eta$. On this support $w\ge1/2$ eventually. The primitive cost $D_X^\epsilon/(A_M\eta)$ vanishes as $X\to\infty$. Since $A_M^{-1}\ll p_0^{1/2}$ and $\sum_{m\asymp X,p\mid m}m^{-1}\ll1/p$, the remainder is $\ll p_0^{1/2}(\eta^2+\eta^{-1}\sum_{p>p_0}p^{-2})\ll p_0^{-1/6}$.
- Take one diagonal subsequence on all principal levels with equal lengths $Z$, point filter at 0 and real coefficients. Use 155(3) with fixed prime omissions, 152 for periodic sums and 074:124–129 for mixing. **045:46–80,81–119 and (4)** supply the direct limit and compact periodization required for the cross. A product of weak limits alone would not justify (9).
- Cauchy gives $O(p_0^{-1/12})$ for direct minus real cross. Only now let $p_0\to\infty$. The projections increase strongly, $f_v$ is norm continuous and $2\log(x/Q)+\log N=2\log x$. Both norms are bounded by $\sqrt{d_0}$, so equality forces full norm and (10). No growing-level uniformity is assumed.
- **Descent, lines 154–162.** Period one conjugated by $w_N$ gives lower step $N$ for $f_0$ via (10), and right translation commutes with left substitution. For bottom row $(Nc,d)$ choose $j$ so $d'=d+jNc$ is a unit mod $M/N$. At each prime dividing $M/N$, either $d$ is already a unit when $p\mid c$, or one class is forbidden. Choose $k=-c/d'\bmod M/N$. Right upper $j$ then lower $Nk$ puts the matrix in $\Gamma_0(M)$.
- Substitution by this product bounds the displacement of $f_0$ by $2\|f_0-\Pi_M f_0\|\to0$. Average the approximants over the finite cosets to obtain level $N$. The modulations of $h$ are dense by Fourier uniqueness on the two axes. The kernel of $R_{aa}(1)I-J^*J$ contains them by norm equality. Thus every $f_v$ is at that level.
- For $p\nmid N,r=\log p$, set $y=f_{v-r}-f_{v+r}$. By 045:162–182, $S_p y=\sqrt p(a_p f_v-T_p f_{v+r})$ is at level $N$ and $T_p S_p y=\sqrt p\,y+p^{-1/2}S_p^2y$. Iteration puts every $S_p^j y$ there. On the group lift the lower steps $N/p^j$ give all real lower translations by local $L^2$ continuity. Their conjugates by upper step one have a different fixed point, so together generate the group. Hence $y$ is constant, then zero by mean zero. Periods $2\log3,2\log5$ force constancy in $v$.
- Return to (9) at **level N with a fixed bump**. The direct-minus-cross limit is zero. The liminf criterion 045(2)–(3) recovers the original laws including bad coefficients, and 035 gives the converse primitive reflections. This avoids selecting any particular twist from a small average.
- **Sign, lines 166–175.** At 2 and 881, Frobenius swaps the two tame order-three lines. The inducing character over the unramified quadratic is trivial on base units with uniformizer value $-1$ by determinant. Degree-zero inductivity and the tame formula give $-G/p$. Only the trace-zero projective line has scalar sum $p-1$ instead of $-1$. Its cubic class is trivial since its square is in the base field. Thus $G=p$.
- Cross-check on the designated AWS worker in $\mathbb F_p[w]/(w^2+w+1)$ using $z^{(p^2-1)/3}$ on $[1,0]$ and $[j,1]$, trace $2a-b$. Trace-zero lines $[1,0]$ and $[441,1]$ respectively give weighted counts $(1,-1,-1)$ and $(587,-294,-294)$ in the three cubic classes. Reduction gives $2,881$, local signs $-1,-1$, real sign $+1$ and global $+1$.
- A negative Fricke law makes $\int_0^\infty P(iu/Q)u^{s-1/2}du/u=Q^s\Gamma_{\mathbb R}(s)^2L(s,a)/(4\sqrt Q)$ entire and antisymmetric under $s\mapsto1-s$. Positive untwisted meromorphic functional equation and $a_1=1$ contradict this. No holomorphy hypothesis enters.
- **(5), lines 175–183.** By (4) either edge along moving heights gives vanishing discrepancy for a fixed sign on a subsequence. Compactness and the preceding argument exclude the negative edge strictly, without an effective gap. Positive attainment forces uniform $b_a+O_{D_1}(L^{-D_1})$. The dyadic mass is $4/3$ over a log interval of length $2T$.
- Independently for the reverse direction, 156(2) and summable $4^{-j}$ errors turn attainment into vanishing integrated nonnegative discrepancies along a subsequence. Keep $j=0$ and take a minimizing height, then freeze it. Under attainment only, 119/125 give $\limsup_L|\int S_m^2Y_{n,L}d\omega_0-c_*|\ll(\log n)^{-1/32}$, fixed $n\ge3$ before $L$, synchronized modulation inside each factor with independent copies.

### Part B | proposed OBS-W2-SIGN revision 2, pending second lineage

**Propose appending a copy of rev 1 with only `revision: 2` and `strongest_surviving_baseline: "none"` changed.** Keep the remaining fields of `tools/OBSTRUCTIONS.json:29–40` unchanged, including open status, rows 4 and 10, keywords, both premises and rival. A genuine input can miss the positive edge while retaining the moment bounds, controls and negative exclusion. The decisive test remains a lower bound attaining $b_a$ at $6/5$ in the genuine $1762^2$ window or a strict deficit. No registry change made.

**Dependency evidence.** Line numbers below refer to `attacks/wave-20/claims.jsonl`. E3 and E4 denote the `CLM-W21-E3R3-` and `CLM-W21-E4R1-` prefixes.
- Exact shortest ledger route is `CLM-CP-W2-133` (810, rev 2, verified_2fam) → `CLM-CP-W2-105` (718, rev 2, verified_2fam) → `CLM-W21-E4R1-001` (314, verified_2fam) → `CLM-W21-E3R3-001` (266, refuted). Also 314 → E3-002 (267, qualified) → 266. The additional direct 314 → 006 (194) is provisional.
- Raw 133:8,123 explicitly calls 105 and also 096 and 119 through 132. Two further routes return to 105 through 125:28,106 and 128:8,121. Raw 105:40–60,96 adds the surviving G/P scope as prose and keeps E4-001. This accounts for `REQUIRES_DRIFT`. The ledger's coarser E4 edges still reach the retired whole card.
- For the range issue follow 133 → 096 (645) → 088 (574) → 083 (569) → 077 (521), raw metadata at 133:123, 096:173, 088:173, 083:153, 077:143. Ledger 077 names 064,075,076 individually. Raw `High frequency and prime bounds CP-W2-075 and 076` triggers the bare-number ambiguity despite those IDs.
- 156:8,71–73,121 (886) names 105 and 133. Raw 182:8,166,223 imports 105,125,156 and directly E4-004 (317) → 266 or 267 → 266. Another declared route is 182 → 175:127 → 174:103 → 133. The regrouping application in 175 is optional for (3).

**Mathematical scope.** See the Wave 21 Epoch 3 R3 source linked at 105:40, lines 32–57,84–91, and Epoch 4 R1 linked at 182:166, lines 41–54,235–250. Compare `attacks/wave-20/ACTIVE_ERRATA.md:296,340`.
- The false R12 is $H_{12}=a_p$ at all types. Type 1 gives $12e$ against $2e$, type 3 gives $0$ against $-e$. The surviving G/P field and ordinary quartic lift, L, R6 and R10 are separately delimited. The correct traces are $A=H_{12}-H_{10}$, $B=H'_{12}-H_{10}$, $V=2H_6-H_{10}$.
- 105 uses integral sextic witnesses, the degree-one prime at 31 with $27\mapsto337\bmod961$ and its squared character $-1$. Formula (2) gives $2e,0,-e$ at types 1,2,3. At 5 it gives $e(-1\pm o\sqrt5)/2$ for A/B and $2e$ for V. No R12 step. 152:18–28 also derives the differences by induced characters of the binary group.
- 133:8–23 uses V and the prescribed Gauss phase to obtain a **control** gap below $c_*$, including constant rotations. V has $\kappa=2$ and logarithmic direct growth. 156 uses the true $\kappa=1$ arrays and cites 133 for comparison. 182 uses W(a,b) only for the untwisted contradiction. Its primitive phase is derived in (6). None of these steps needs false R12, the erroneous U1 conjugation, or double-zero sufficiency (orders 2 versus 3). **E4-004 as a card is qualified**, even though its untwisted computation survived. No mathematical propagation of R12 found. The graph taint is real.

**Tool evidence and alternatives.** Read `attacks/wave-23/anti_incrementalism_live_pilot_postpatch_20261214.json`, SHA-256 `2f55b117f85fea6d9503457d3a62fbcd132e36b5b3bf609a6ac28aee60273bf1`. The pinned read-only `python3 -B -O tools/anti_incrementalism.py pilot-scan --json` on the designated AWS worker returned **65**, `SI_BLIND_WORKER isolation: access refused` (31–46,491–496,1416–1419). Isolation remained set. Candidate assessments below use the supplied pilot and source inspection. A fresh alternate-pin tool verdict is outstanding.
- Source 415–471,484–488,631–656,1345–1388 merges extra requirements and flags even verified bin-2 ancestors. The supplied `baselines["OBS-W2-SIGN"]` gives 133 tainted, ineligible, one retired ancestor and **37 total** issues. The 35 provisional entries are 006,045,053–056,064,071–096 and E3-001/002. Add the retirement of E3-001 and the unresolved 077 range.
- Source 854–875 requires a registered, present, nonprovisional target with zero issues for mechanism eligibility. `none` has no ancestors or issues and disables that eligibility. 105 has four issues, E4-004 three, 156 has 57. Raw-only 174 and 182 have 75 and 84 walk issues respectively and would be missing as pins. The 182 premise mention is also reported separately.
- Clean narrower comparator **`CLM-W23-P1-017`** (952, rev 2, verified_2fam, bin 1, no requirements, row 4). Zero retired ancestors and zero reported issues, inferred from its empty requirements and absence from pilot dependencies under 1494–1502. See `attacks/wave-23/astra63_w23_triage_p1.md:184–192` and errata:399. Forward matching gives $J_L\to c_*$ under (i) and forward (ii). Reverse requires tightness and a uniform failure bound. Neither arithmetic transfer nor genuine attainment is supplied. 016 (951) supplies only primitive replacement.
- Among verified bin-1 CP-W2 cards free of retired ancestors the minimum is **three** issues each for 123 (800, provisional 089–091, direct energy) and 126 (803, 054–056, restriction). The signed 127 has eight, 121 has 33. The zero-issue bin-2 imports 034,035,045,072 are themselves provisional. I would not substitute a different statistic or a control for the full signed benchmark.
- **Sign-off test.** A nonblind reviewer can append each candidate revision in memory to the original JSON array, pass `validate_obstructions(records)` into `pilot_scan(obstructions=...)`, then inspect `baselines["OBS-W2-SIGN"]`. Compare 133, 017, `none` and, after registration, 182. Confirm zero retired ancestors, zero issues, eligible status for any positive pin and exact scope.
- Before promoting 182, independently audit the paper, bind scoped G/P and untwisted W facts, reconcile proof hashes (103 and 144–146 at ledger 682,874–876 still rev 1), spell out the 077 and 107/108 ranges, and resolve the 174 mention and provisional inputs. Two-family review of 182 alone leaves inherited problems. No dependency edits or awards here.

## 3. HUNCHES & UNEXPLORED BRIDGES

none

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**The requested zero-tautology condition fails.** The fault probes changed functions in memory on the designated AWS worker under `-B -O`. A survivor refers to the indicated oracle, independent of source-string mutation anchors. These are verifier qualifications for the coordinator's errata queue. The one-new-file brief excludes an errata edit.

- **V103:30–40.** $2w(w-1)+w$ divided by $w^2$ is the asserted fourth loss by algebra. Weights normalize by their own sum. Changing both sides of the inverse-energy check from $j^{-2}$ to $j^{-1}$ still passes `verify()`. Independent convolution of the four quarter-turn steps at widths 2,5,13,31 gave $3/2,9/5,25/13,61/31$. The overlap test at 14–28 is substantive.
- **103/181 paper boundary.** With $c_L(p,1)=1_{\log p>4L}$ and higher labels zero, the eventual PNT holds at each fixed $L$ with $G=1$. Every observed term vanishes since $T\le2\ell\le4L$, even for diffuse weights on $[\sqrt L,2\sqrt L]$. This defeats the old reading. It violates (W).
- **V158:25–33,48–72.** Replacing `char(t,n)` everywhere by 1 survives `verify()`. The same local inverse and convolution cancel. The mixed flags are still exercised. Test the character separately against the number of roots minus one at odd primes. An independent check at $3,5,7,11,13,17,19,23$ for the script's five $t$ values includes $\chi_{-3}(5)=-1$.
- **V166:61–63, V167:36–43, V172:59–64, V173:39–52.** The recursive inverse is checked against its defining sum, the low support inequality follows from the branch, $q$ is unused in the squared scale cancellation, and a partition sum and $\nu/2-3\nu/5=-\nu/10$ alone do not test the split. Retain the independent transport, regrouping, offset and small-interval checks. V163, V165, V170 and V178 include numerical complex comparisons.
- **V178:66–83.** In `arcs()` adding the point $0/1$ passes even at center $0/1$. The test is $w=b/(qX)\ge1/(2qX)$ with $b=1,3,9$ regardless of the points. Measure actual circle distances. Independently their minima on the unaltered grids satisfy the lower bound by reduced spacing, with $m\le2X$ and $q<X$.
- **V179:64–83.** Clearing `flags` just before the last loop passes `selectors()`. Counting a subset of divisors can never exceed $\tau(m)$. Compare actual incidence sets to all divisors, e.g. $m=e=15$ needs $1,3,5,15$ even though $l=1$. The earlier Gram test has real content.
- **V180:47–49.** The terminal fault also changes $\Delta_{27}(-9)=-3$ to zero at even valuation. Restricting the fault to square prime powers $v=p^{2j}$ isolates odd valuation and still fails at Laurent branch $(9,0)$. At $Q=1762,d=k=\sigma=1,n=7$, $D\equiv3\bmod9$, $B_9=-6$, whereas retired 148(2) gives zero.

## 5. DO-NOT-REDO & KILL CRITERIA

- If a proof truncates $t$ before the large-$z$ grouping, restores the moving unit sieve after masking, omits the missing lift or interchanges $p_0$ and $X$, reject that step.
- If it infers positive attainment from a negative gap, absolute moments, the V control or finite loss, retain the rival countermodel. If a proposed pin still inherits a retired card, keep it out of the mechanism baseline.
- Replace the vacuous guards with independent oracles before claiming a clean verifier audit. Preserve the finite witnesses above. No promotion from this dossier.

Self-seal uses UTF-8 and final LF with only the following report digest replaced by 64 ASCII zeros. Verifier digest is SHA-256 of the sorted `sha256sum verify_cp_w2_*.py` output in the staged script directory.

```yaml
completion_record:
  proved: "[theorem | unchecked | finite_test] Reproduced all 29 distinct replays and repaired enclosures on 52 primitive even twists. No two-family credit."
  open_assumptions: "Independent paper and verifier audit, nonblind alternate-pin scan and genuine positive attainment at conductor 1762 squared remain open."
  hunches: "none"
  refuted: "The pointwise-only moving PNT reading and a zero-tautology verdict fail. The retired raw H12 equality is unnecessary for the scoped sign proof."
  do_not_redo: "Reject a masked unit sieve, premature kernel truncation or saturation inferred from negative exclusion."
  gate_c_delta: "0/6 anchors, 0/41 files. Gate D unchanged."
  research_leverage: "MEDIUM — isolates surviving verifier gaps and separates the sign argument from the retired dependency."
  audit_needed: "Distinct lineage on the five attack points, scoped field inputs and the proposed no-baseline revision."
  next_attack: "Test positive edge attainment or a strict deficit for the full-denominator sum at x = 6/5 with all primitive corrections."
  deliverables_sha256:
    report: "attacks/wave-23/preaudit_cp_w2_158_182_and_repin.md 607a72561fff92778173d5930c2227851d2dba38f5ea5a0dd7b4f4e36c1a8ba6"
    verifier: "designated AWS worker preaudit_w2b_0859z sorted script manifest eedb20b4abc7b1995b0e8f773d9732cb9add6fe0e867b587d657453a49be75b7"
    inbox: "none"
```
