"""Exact factor count and interpolation costs. Run with python3 -IBS."""
from collections import defaultdict
from math import comb
if not __debug__:
    raise SystemExit("Verification requires assertions. Run python3 -IBS fields/count_slots.py from the reproduction directory.")
M=191
# For 42 signed integers with sum abs <=191 the number is <=2^42*C(233,42).
# No carry when encoding nonnegative coefficients by the weight u of positive entries.
BITS=256
assert (1<<42)*comb(233,42)<1<<BITS
mask=(1<<BITS)-1
p=[{0:1}]+[{} for _ in range(M)]
for d,s in [(1,-1),(1,1),(2,1),(2,-1)]:
 # Factor (1-X^d Y^d)/((1-X^d t^s)(1-Y^d t^-s)).
 # total degree tracked by m and X exponent by the packed bits, derivative by e.
 q=[defaultdict(int) for _ in range(M+1)]
 for m in range(M+1):
  q[m].update(p[m])
  if m>=d:
   for e,v in q[m-d].items():
    q[m][e+s]+=v<<(BITS*d)
    q[m][e-s]+=v
  if m>=2*d:
   for row in (p[m-2*d],q[m-2*d]):
    for e,v in row.items(): q[m][e]-=v<<(BITS*d)
  assert all(v>=0 for v in q[m].values())
 p=q
a=[sum(v for e,v in row.items() if e>0) for row in p]
for d in [2,4]:
 # The two remaining factors have zero derivative.
 a=[sum((a[m-d*abs(k)]<<(BITS*d*max(0,k))) for k in range(-(m//d),m//d+1)) for m in range(M+1)]
def unbox(n,m):
 assert n>=0 and n>>(BITS*(m+1))==0
 return [(n>>(u*BITS))&mask for u in range(m+1)]
# Independent signed enumeration for the first nine layers.
def small(j,m,e,u):
 if j==6:
  return (1<<(u*BITS)) if m==0 and e>0 else 0
 d,s=[(1,-1),(1,1),(2,1),(2,-1),(2,0),(4,0)][j]
 return sum(small(j+1,m-d*abs(k),e+s*k,u+d*max(k,0)) for k in range(-(m//d),m//d+1))
assert all(a[m]==small(0,m,0,0) for m in range(9))
v=[1]+[0]*M
g=[1]
for j in range(1,8):
 v=[sum(a[i]*v[n-i] for i in range(n+1)) for n in range(M+1)]
 vals=[unbox(w,m) for m,w in enumerate(v)]
 assert all(row==row[::-1] for row in vals)
 g.append((sum(vals[M][:96]) if j==7 else sum(sum(row) for row in vals[:M-7+j+1]))*2**j)
c=vals[M][:96]
assert sum(c)*2==154237561952910124572423081003044193324178962
N=2**14*sum(t*t for t in c)
D=N*12**14
assert D>10**105
print('c[0..95]',*c)
print('sum c',sum(c))
print('hypersurfaces',N)
print('degree in slot 15',D)
print('g',*g)
E=[]
for j in range(1,11):
 r=g[min(7,j)]*g[max(0,j-7)]
 E.append(r*133**(j-1)*132*764)
print('phase union budgets',*E)
R=2+8*18201+16*29756
assert 14*R==8703884
P=N*2**10*12**4
assert max(E)<P and 14*R+P<10**98 and D==6**10*P
print('phase max',max(E))
print('final slot rational roots budget',P)
print('total avoidance',14*R+P)
print('ratio',6**10)
