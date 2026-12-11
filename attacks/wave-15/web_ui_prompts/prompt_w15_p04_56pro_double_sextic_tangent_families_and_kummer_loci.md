# W15-P04 · A moving family missing the singularities on ADE double planes and Kummer quotients

Read the attached statements-only TAR at `3cc066b`. Member citations use basenames. The 41-member TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Over ℂ take a reduced plane sextic B whose double plane X has only rational double points. Write S→X for the minimal resolution, R for the exceptional divisor and U=S∖R=X_reg. Use the intrinsic Kobayashi pseudodistance on U. For the 2E₈+A₃ branch sextic B given by y³z³−5x²y²z²+15x⁴yz−8x⁵(y+z)+5x⁶=0, a moving tangent line avoiding all singularities has pullback with compact genus-one normalization. The family covers a dense set and connects through its intersections. This proves vanishing on all U (the closed B269 problem). The 4D₄+3A₁ example has a moving conic analogue. Use those conclusions as inputs. The new question is a uniform proof by branch type that applies without the explicit special pencil, or an example obstructing that proof.

1. If B has a nonlinear component, study its dual curve. Prove that a dense family of smooth-point tangents avoids every singular point of B and has residual odd intersection multiplicity at at most four points. Handle flexes, bitangents, dual lines from singular points, nonreduced pullbacks and disconnected normalizations explicitly. Establish that lifted compact curves sweep U and share a single zero-distance class, including both sheets. Justify the passage from the dense class to every point. State the resulting range of Picard ranks and ADE root ranks separately.
2. If B consists of six lines, classify the incidence types allowed by the ADE assumption. In the dual plane select four points representing branch lines and consider the pencil of conics through them. Its dual conics are tangent to four chosen lines. Show when a general primal conic avoids every crossing or triple point and intersects the other two lines suitably. Determine whether such a four-line selection exists in every allowable configuration. If a configuration defeats the pencil, give the incidence table and a different covering family or a proved obstruction. For conics, count branch points on their normalizations. A method's failure leaves the intrinsic metric question open.
3. For each product E₁×E₂, compare the smooth resolution Km(E₁×E₂) with U=(E₁×E₂∖(E₁×E₂)[2])/{±1}. Construct chains using translates of both elliptic factors, track stabilizers and show how to connect or approximate endpoints whose coordinates are 2-torsion. Include isogenous and CM factors. An arbitrary contraction of additional curves requires new boundary data. For singular K3 in the sense ρ=20 and rank-19 K3 outside the double-plane or product hypotheses, specify a polarization, contraction and allowed punctures before making a universal assertion.
4. Test a rational-curve chain or genus-one fibration on the resolution as an independent criterion. For a proposed fibre class write its intersection with every exceptional curve and the number of points removed on a general normalized fibre. A rational component retains zero intrinsic pseudodistance after at most two punctures. A smooth elliptic component does so when compact. Decide whether horizontal connectors and coverage survive on the specified U. When the exceptional root rank equals the Picard rank minus one, check the signature of its orthogonal complement before choosing an isotropic fibre there.
5. For an archive consequence transport actual chains between affine-cone representatives of two distinct projective points outside a proposed proper exceptional set. Justify local lifts and scalar rescalings. The cone and its chain metric are explicit in BombieriLangHeights.lean:236-243 and BombieriLangHeights.lean:284-289. Vanishing on compact S by itself does not supply chains inside U.

## Python 3.12 + SymPy starter

```python
import sympy as s
l = s.symbols("l")
dual = s.Matrix([[0, 1, l], [1, 0, -1-l], [l, -1-l, 0]])
primal = dual.adjugate()
for v in [(1,0,0),(0,1,0),(0,0,1),(1,1,1)]:
    v = s.Matrix(v)
    assert s.expand((v.T*dual*v)[0]) == 0
assert s.factor(dual.det()) == -2*l*(l+1)
assert (dual*primal-dual.det()*s.eye(3)).applyfunc(s.expand) == s.zeros(3)
for v in [(1,2,3),(3,2,1)]:
    v = s.Matrix(v)
    print("residual tangency parameters", s.factor((v.T*dual*v)[0]))
lines = [s.Matrix(v) for v in [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,2,3),(3,2,1)]]
from itertools import combinations
for a,b in combinations(lines,2):
    v = a.cross(b)
    assert s.expand((v.T*primal*v)[0]) != 0
print("branch budget for a conic tangent to four lines", 6*2-2*4)
```

Return a branch-type table with the chosen family, degree of the moving curve, punctures, sheet connectivity and metric verdict. Give the strongest quantified theorem obtained and identify exactly which remaining K3 models it covers.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
