# C1. Logarithmic energy of distinct points in the plane

Fix a compactly supported, atomless Borel probability measure \(\mu\) on
\(\mathbb C\). For every \(w\in\mathbb C\), assume \(t\mapsto\log|w-t|\)
is integrable for \(\mu\) and that the resulting finite potential
\(V(w)=\int\log|w-t|\,d\mu(t)\) is continuous. Put \(I=\int V\,d\mu\).

Let \(A\colon\mathbb C\to\mathbb R\) have \(\mu\)-integrable logarithm,
with \(D_\mu=\int\log A\,d\mu\). For \(\mu\)-almost every \(w\), require
\(A(w)\ge 1\) and, at that same \(w\), for every \(r>0\),
\(\mu(B(w,r))\le\min(1,A(w)r)\). The balls are open. No uniform upper
bound on \(A\) is assumed.

For every integer \(q\ge1\) and every injective list of complex points
\(y_0,\dots,y_{q-1}\), including points on the support, the ordered sum satisfies
\[
 \sum_{i\ne j}\log|y_i-y_j|
 \le 2q\sum_i V(y_i)-q^2 I+
       12q\bigl(1+\log(2q)+D_\mu\bigr).
\]
All logarithms are natural. Values assigned to the logarithm at zero
are immaterial under the integrals by atomlessness and the almost
everywhere lower bound on \(A\). Each discrete diagonal is omitted.

## Downstream use

The first application in section 4 concerns the \(m\) distinct roots
\(\rho_i\) of the monic cofactor \(g\). Let \(d\ge 8(m+1)\), \(H,S\ge0\)
and \(T=1+\log d+(H+S)/d\). The consumer supplies the above hypotheses
with \(q=m\), \(D_\mu\le100T\), \(\sum_iV(\rho_i)=J/d\),
\(I=H/d+J/d^2\), and the identification of \(D_g=\log|\operatorname{disc}g|\)
with the ordered sum for those roots. The adapter must yield
\[
 D_g\le \bigl(2m/d-(m/d)^2\bigr)J-m^2H/d+2000mT.
\]
The construction of the pencil measure, those input identities, and the
subsequent resultant and discriminant estimates lie outside C1.
