# Front 1 · two-prime ghost determinant

## A scalar perturbation that gives strict improvement

[derived] The answer to the scalar question is **yes**. Let $\phi=T^2+1$, $C=\Phi_{12}=T^4-T^2+1$, and $H=\phi^3(T^2-1)$. All four points where $|H|=\sqrt{27}$ are zeros of $C$. A single admissible section vanishing at those points gives a strict improvement after multiplication by sufficiently many copies of $H$. This argument uses compactness of the circle and ordinary polynomial degree.

[derived] One such section is $B=\phi^{24}(T-1)^{12}C$. It is monic of degree $64$ and belongs to both eighth-block ideals $I_p^{24}$. The identities $\beta+\beta^{-1}=18$, $(\beta-1)^2=16\beta$, $\phi(\beta)=18\beta$, and $C(\beta)=321\beta^2$ give $v_2(\Delta(B))=96$ and $v_3(\Delta(B))=98$. Its determinant is nonzero.

[derived] For $r\ge0$, set $P_r=H^r B$, with block parameter $r+8$. Write $h=|H|/\sqrt{27}$. On a neighborhood of the four maximizers, continuity and $B=0$ there give $|B|<(\sqrt{27})^8/2$. On its compact complement $h\le\rho<1$, so $h^r |B|\le\rho^r\|B\|_\infty$. Hence $\|P_r\|_\infty<(\sqrt{27})^{r+8}$ for all sufficiently large $r$. Fixing one such $P_r$ and taking its powers gives the strict coefficient rate by Parseval and Cauchy–Schwarz. For every integer block parameter, a bounded remainder of powers of $H$ fills the gaps.

[read] The benchmark, the two prime ideals, and the twelfth-root obstruction are given in [the attack specification](../../wiki/pages/11-spec-tests-and-proof-attacks.md#1-a-two-prime-ghost-cluster-determinant). The construction respects that obstruction.
