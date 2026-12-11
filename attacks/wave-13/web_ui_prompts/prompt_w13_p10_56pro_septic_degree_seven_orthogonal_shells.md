# W13-P10 · Degree-seven classes via short vectors perpendicular to the plane class

Use the attached statements-only TAR at `c338301`. Source ranges below are inclusive and use member basenames.

The source `FourTermEquation.lean:22-35` concerns heights of points. The task here is geometric over $\overline{\mathbb Q}$. Use the following independent geometric input of Module 83 and the degree-six census.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

Let $X_7:\sum x_i^7=0$ in $\mathbb P^3$, with $H^2=7$, $K=3H$. The 147 Fermat lines are indexed by three pairings $ij|kl$ and $a,b\bmod7$, with equations $x_i=-\zeta^ax_j,\;x_k=-\zeta^bx_l$. The Gram matrix $G$ has diagonal $-5$, off-diagonal intersection 0 or 1, rank 91, and the line classes generate the numerical lattice integrally (index one). The index $7^4$ for a list of relations in the kernel is a different index. Use the saturation result together with its geometric identification in characteristic zero. Known classes below degree seven are the lines, 343 plane quartics, 147 plane-sextic pencils and 1,029 rigid space sextics. The latter have equations $e_2=se_1^2,\ e_3=(2s-1)e_1^3,\ 7s^3-7s^2+1=0$ up to diagonal scaling. A plane quartic is residual to a coplanar triangle, a plane sextic to a line.

Replace the earlier mod-seven incidence-grid enumeration by a certified short-vector or theta-series computation. Set $v=D-H$. For $D\cdot H=7$ one has $v\in H^\perp$, with positive norm $N=-v^2=7-D^2$. This complement is negative definite before sign reversal and $N$ is even. Enumerate every orbit in the requested window $D^2\ge-14$ ($0\le N\le20$), giving counts before and after positivity tests. State what “positive” means at each stage. Then extend through $N=30$ to cover all integral nonplanar septics. By adjunction $D^2=2p_a-23$ and the space Castelnuovo bound is $p_a\le6$. In particular smooth genera $0,1,2,3$ need $N=30,28,26,24$. Singular curves of the same geometric genera can lie on different shells. Do not eliminate them by substituting geometric genus in adjunction.

Construct a primitive integral basis or glue-coset decomposition for $H^\perp$, with determinant/Smith and degree checks. Use exact enumeration with a short-vector bound, an orbit mass or independent sieve check, and an encoding of representatives from which all counts can be replayed. For every surviving shell test $D\cdot L\ge0$, known quartic/sextic intersections and negative fixed components. In a plane a degree-seven integral member is the entire plane section of class $H$. Its possible singularities need a separate genus analysis. Treat $2H-D$ residual to a quadric, as well as containing cubics and their residual schemes, including nonreduced cases. Use actual effectivity or geometry for a claim of existence. When $D^2<0$, uniqueness of an integral representative gives a further stabilizer or descent test.

## Python 3.12 + SymPy starter

```python
from itertools import product
from sympy import Matrix

# A split prime recovers geometric incidence of these defined lines.
p, z = 29, pow(2,4,29)
assert pow(z,7,p) == 1 and z != 1
def line(pair,a,b):
    i,j,k,l = pair
    pts = set()
    for s,t in [(1,t) for t in range(p)] + [(0,1)]:
        v = [0]*4
        v[i],v[j],v[k],v[l] = -pow(z,a,p)*s,s,-pow(z,b,p)*t,t
        inv = pow(next(n%p for n in v if n%p),-1,p)
        pts.add(tuple(n*inv%p for n in v))
    return pts
pairings = ((0,1,2,3),(0,2,1,3),(0,3,1,2))
lines = [line(q,a,b) for q,a,b in product(pairings,range(7),range(7))]
meets = [int(bool(lines[0] & L)) for L in lines[1:]]
assert len(lines) == 147 and sum(meets) == 26
for e in sorted(set(meets)):
    G = Matrix([[7,1,1],[1,-5,e],[1,e,-5]])
    d = Matrix([1,1,-1])   # H+L_1-L_2
    print("square, intersection with L_1", (d.T*G*d)[0], (G*d)[1])
print("space septic shells", [30-2*g for g in range(7)])
```

## Return

Return the orbit counts, primitive vectors and verification criterion, plus a separate verdict for numerical feasibility, effective reducible classes and actual integral curves. If exhaustion is incomplete, identify the exact shells/cosets left and the first new complete exclusion. Distinguish the arithmetic genera from the normalization genera in the final table.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
