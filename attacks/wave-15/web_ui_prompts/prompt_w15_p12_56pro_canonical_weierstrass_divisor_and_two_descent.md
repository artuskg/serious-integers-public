# W15-P12 · The weighted Weierstrass divisor, theta characteristics and descent of the canonical sextics

Read the attached statements-only TAR at `3cc066b`. Member citations use basenames. The 41-member TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Set K=ℚ(s)=ℚ(ζ₇)⁺ with 7s³−7s²+1=0. For each conjugate s take C_s⊂ℙ³ cut out by Q=e₂−s e₁² and C=e₃−(2s−1)e₁³, with elementary symmetric eᵢ. Each smooth canonical (2,3) curve has 343 diagonal translates on X₇. The translating matrices may require ζ₇. For geometric results transport along these isomorphisms. For arithmetic results specify a K-model, any descent twist and the field of the map. The archive ambient bound FourTermEquation.lean:22-35 does not count points on these curves.

Take as a starting calculation that the symmetric matrix of Q has eigenvalues −1/2 with multiplicity 3 and (3−8s)/2 with multiplicity 1. Prove its determinant is nonzero for every seed and decide where its two geometric trigonal pencils are individually rational or live on nonsplit conics. For a genus-four nonhyperelliptic curve, an effective even theta characteristic has h⁰=2 and gives a vanishing theta-null. Explain exactly which quadric case permits one and how many even and odd theta characteristics there are over an algebraic closure. Do not infer that either ruling on a smooth quadric is itself a theta characteristic.

Find the characteristic-zero Weierstrass divisor as a scheme or a list of algebraic orbits with equations. Its total weight is 4³−4=60. Determine the actual number of distinct points, the vanishing sequences, gaps and multiplicities, including e₁=0. Work on a smooth affine chart with a uniformizer or construct the canonical Wronskian globally. Clear denominators with pole divisors tracked. Use S₄ stabilizers, local jets and Galois descent to certify exact orbits and the total degree. A free-orbit count or a numerical list of sixty roots does not certify simplicity. At e₁=0 check the orbit of [1:−1:i:−i]. On x₀=1 take t=e₁. The four coordinate branches are roots of z⁴−tz³+s t²z²−(2s−1)t³z−1+t−s t²+(2s−1)t³. The starter computes a single good-prime jet as a check on a characteristic-zero answer.

For J=Jac(C_s) over K, test the isogeny from the alternating-group quotient E_A given by w²=disc_z(z⁴−z³+s z²−(2s−1)z+u) and three transposition quotients E_T given by y²=(1−x)[1+3x−4s(x+1)²+4(2s−1)(x+1)³]. Prove the maps and tangent-space ranks if using this product. Carry out a global 2-descent or isogeny descent on the factors over K, giving étale algebras, units/classes, primes above 2 and bad reduction, real images, local restriction matrices, 2-torsion and independent global points. Deduce lower and upper Mordell–Weil ranks. Rank is isogeny invariant but 2-Selmer groups require attention to the isogeny kernel at 2. Give a K-point bound for C_s. Check the signatures of Q at all real places first. Local Euler factors or root numbers alone give no certified rank.

## Python 3.12 + SymPy starter

```python
from sympy import GF, Matrix, symbols, factor
from sympy.polys.matrices import DomainMatrix
s=symbols("s")
M=Matrix(4,4,lambda i,j:-s if i==j else (1-2*s)/2)
assert factor(M.det()-(8*s-3)/16)==0
p,a,order=29,7,7
def coeff(power,k):
    values=[1]+[0]*k
    for _ in range(power):
        values=[sum(values[j]*branch[i-j] for j in range(i+1))%p for i in range(k+1)]
    return values[k]
branches=[]
for root in [1,28,12,17]:
    branch=[root]+[0]*order
    for k in range(1,order+1):
        F=coeff(4,k)-coeff(3,k-1)+int(k==1)
        if k>=2: F+=a*coeff(2,k-2)-a*int(k==2)
        if k>=3: F-=(2*a-1)*(coeff(1,k-3)-int(k==3))
        branch[k]=-F*pow(4*root**3,-1,p)%p
    branches.append(branch)
ranks=[DomainMatrix.from_list([v[:k+1] for v in branches],GF(p)).rank() for k in range(order+1)]
jumps=[i for i,(old,new) in enumerate(zip([0]+ranks,ranks)) if new>old]
assert jumps == [0,1,2,3]
print("special fibre canonical orders",jumps,"weight",sum(jumps)-6)
```

Return the weighted geometric divisor, rationality fields for the rulings and theta data, and a separate arithmetic table for the seeds and any verified K-descents of their translates. Give exact rank intervals and identify unresolved local images, independence or descent steps.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
