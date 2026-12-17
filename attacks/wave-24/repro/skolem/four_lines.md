# One four-line request for a family of recurrences

**Paper implication.** Two independent reviews of the argument agree within the positive effective height grant, the prescribed syntax and the preliminary recurrence reductions. The local [Lean calculations](R31Effective.lean) cover the parameters, section values, period and normalization. A fresh kernel check of these calculations does not certify this entire implication.

Take coefficients $(2,-3,2)$ and initials $(c,c+D,c+D)$ for nonzero integers $c,D$. For $0\le r<P=(12^7)!$ put $n=Pm+r$. Write $\alpha=(1+\sqrt{-7})/2$, $\beta=1-\alpha$, $\lambda=\alpha/\beta$. The characteristic polynomial is $(X-1)(X^2-X+2)$ and the sequence is $c+D(\alpha^n-\beta^n)/(\alpha-\beta)$. The two factors of 2 are coprime of norm 2. At the place of $\beta$, $|\lambda|=2$. Thus the two dominant powers remain distinct on every progression. The ratio has infinite order, so the single free phase can cancel the two equal-modulus leading coefficients while preserving all relations. The preliminary hit reduction, for any test parameter and $m\ge1$, gives
$$
|D(\alpha^n-\beta^n)/(\alpha-\beta)|\le2^m,\qquad |1-\lambda^n|^2 2^n\le7\cdot4^m .
$$
With $n\ge24m$ this gives $|1-\lambda^n|\le(5/4)^{-n}$.

Use the same field $\mathbf Q(\alpha)$ and plane for every input, the identity lift, degree one and tolerance $1/960$. The four lines are $UVW(U+V+W)=0$. Every triple of coefficient vectors has unit determinant up to sign. The log canonical line is $\mathcal O(1)$ since $-3+4=1$. On $[1:Z:t]$ the patch adjoins $1/(Zt)$. Use sections $U,V,W,U+V+W$ and $U,V,W$, with negative lists consisting of 1, as in the [request](R31Effective.lean). Exclude the places over two.

Take **any** valid proper cut and positive intercept $C$. In the sole patch, substitute for the inverse and clear monomial denominators to obtain a nonzero $H(Z,t)$. Choose a nonzero coefficient $A(Z)=\sum a_i Z^i$ of a power of $t$, with degree $d$. Take $b\ge0$ with $2^b>|a_i/a_d|_\beta$ for all $i<d$. Then $H(-\lambda^n,t)$ is nonzero for $n\ge b$ by strict dominance. Put $N=\deg_t H+2$. Among $t=i4^{-n}$ with $1\le i\le N$, one avoids both the cut and $g=1+Z+t=0$, where $Z=-\lambda^n$.

For $n\ge N$ one has $N\le2^n$. Hence $|g|\le2(5/4)^{-n}$, giving $\log|Z/g|>n/60$ for $n\ge59$. At good places away from $i$ the first three coordinates are units. Each contact forces positive order of $g$ and its weight is paid by the height of $t/g$. Places over factors of $i$ cost at most $\log N$. The four-section height dominates the height of $[g:t:Z]$, while the ordinary height is at most $4n+\log N$. With absolute discriminant 7 the granted inequality therefore forces
$$
 n/60 < \log N+7+(4n+\log N)/960+C \le \log n+3N+7+C+n/240 .
$$
This fails for $n>\max(230400,240(3N+7+C))$ by the budget estimate in the local calculations. Since $n\ge m$, the strict cutoff $\max(b,N,59,230400,240(3N+7+C))$ works. All response costs are computed after receiving a valid answer. No numerical solver value has been assumed.

### LOAD-BEARING conclusions

On the listed grants a single fixed request covers every indicated residue and test parameter.

### UNRESOLVED questions

The external solver and the preliminary hit reduction are inputs. General reachable requests remain open.

### HUNCHES

None.

### NEGATIVE REGISTER

At zero residue the initial hit prevents a blanket non-strict exclusion from index zero.

### DO-NOT-REDO

Keep the cutoff strict and accept every valid answer.

```yaml
completion_record:
  proved: "On the listed grants a single fixed request covers every indicated residue and test parameter."
  open_assumptions: "The external solver and the preliminary hit reduction are inputs. General reachable requests remain open."
  hunches: "none"
  refuted: "At zero residue the initial hit prevents a blanket non-strict exclusion from index zero."
  do_not_redo: "Keep the cutoff strict and accept every valid answer."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Uniform response cost on one fixed family"
  audit_needed: "The external solver and the preliminary hit reduction are inputs. General reachable requests remain open."
  next_attack: "Realize the general shifted graph with its projection."
  deliverables_sha256:
    evidence: "attacks/wave-24/repro/skolem/R31Effective.lean f8721f7b7e425bbd3e3da756cfd19f0bafc457389cd89f7123b13e8273dc83b1"
```
