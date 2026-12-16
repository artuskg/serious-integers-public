"""Test the rationalized four-leg maps and the catalyst, not just Q(i) moments."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from jets import maps, first, require, q, contract, cluster_sign


# Coefficients of K[a]/(a^d-c) on each leg, as tuples of four exponents.
def mul(P,Q,d,c):
    out = defaultdict(int)
    for left,v in P.items():
        for right,w in Q.items():
            z = tuple(x+y for x,y in zip(left,right))
            out[tuple(x%d for x in z)] += v*w*c**sum(x//d for x in z)
    return {k:v for k,v in out.items() if v}


def etale(d,c):
    # Separability element for two factors is (1/d) sum a^j tensor a^(-j).
    O = {(0,)*4:F(1)}
    for h in range(1,4):
        E = {(0,)*4:F(1,d)}
        for j in range(1,d):
            z = [j,0,0,0]
            z[h] = d-j
            E[tuple(z)] = F(1,d*c)
        O = mul(O,E,d,c)
    require(O and mul(O,O,d,c)==O,'idempotent')
    image = [0]*d
    for z,w in O.items():
        image[sum(z)%d] += w*c**(sum(z)//d)
    require(image==[1]+[0]*(d-1),'multiplication')
    for j in range(d):
        out = [mul(O,{tuple(j if h==l else 0 for h in range(4)):1},d,c) for l in range(4)]
        require(all(v==out[0] for v in out),'leg mismatch')
    print(f'a^{d}={c}: catalyst PASS')
    return O


def cl4():
    # Map each pair of bits via (442), with 1/4 on the first output.
    # Compose each leg directly with its map from 4 letters to two.
    vec = [(1,0),(0,1),(1,1),(1,-1)]
    scalars = [F(1,4),F(1,4),F(-1,16),F(-1,16)]
    def pair(l,t,b):
        s,r = t&1,t>>1
        if l==0:
            return F(int(s==r==b),4)
        if l==1:
            return (-1)**(r*b)
        if l==2:
            return int(s==b)
        return (-1)**(s*b)
    P = [[[(p,0,sum(pair(l,t%4,j%2)*pair(l,t//4,j//2)*vec[j][p]*
                    (scalars[j] if l==0 else 1) for j in range(4))) for p in range(2)]
          for t in range(16)] for l in range(4)]
    # Separate contraction with four raw leg matrices.
    O = {}
    for z in product(range(2),repeat=4):
        v = sum(cluster_sign(x,y,4)*prod(P[l][t][z[l]][2] for l,t in enumerate((x,y,x,y)))
                for x,y in product(range(16),repeat=2))
        if v:
            O[z] = v
    return O


def rationalize(omega):
    mp,A,B = maps(*first())
    a,b,c,d = mp
    ref = contract(4,mp)
    # Expand each map over Q in basis 1,J where J sends (1,i) to
    # (i,-1). Keep the four choices separate until acting on Omega.
    def parts(z):
        z = q(z)
        return [(h,v) for h,v in enumerate([z.r,z.i]) if v]
    raw = defaultdict(int)
    for x,y in product(range(16),repeat=2):
        sgn = cluster_sign(x,y,4)
        for (i,p,u),(j,h,v),(k,r,w),(l,s,z) in product(a[x],b[y],c[x],d[y]):
            for (e,t1),(f,t2),(g,t3),(h2,t4) in product(parts(u),parts(v),parts(w),parts(z)):
                raw[(i,j,k,l,p+h+r+s),(e,f,g,h2)] += sgn*t1*t2*t3*t4
    def act(inp):
        data = defaultdict(int)
        for (index,mask),val in raw.items():
            if val:
                for source,amplitude in inp.items():
                    # J flips the bit and negates exactly on input bit 1
                    new = tuple(b^m for b,m in zip(source,mask))
                    data[index,new] += val*amplitude*(-1)**sum(b*m for b,m in zip(source,mask))
        return {key:z for key,z in data.items() if z}
    output = act(omega)
    # Full comparison, including the positive Laurent tail. Separately
    # compare the nonpositive part with the rational desired tensor.
    rotate = mul(omega,{(1,0,0,0):1},2,-1)
    lifted = {(key,z):v.r*w for key,v in ref.items() for z,w in omega.items() if v.r}
    lifted.update({(key,z):v.i*w for key,v in ref.items() for z,w in rotate.items() if v.i})
    require(output==lifted,'lift of tail or leading terms')
    goal = {((i,j,i,j,0),z):w for z,w in omega.items() for i,j in product(range(A),range(B))}
    require({t:w for t,w in output.items() if t[0][-1]<=0}==goal,'descent')
    require(omega[(0,0,0,0)]==F(1,8),'final restriction scale')
    require({key:8*w for (key,z),w in output.items() if z==(0,0,0,0)}==
            {key:v.r for key,v in ref.items() if v.r},'postselect')
    broken = dict(omega)
    broken[(1,1,0,0)] *= -1
    require(any(k[-1]<0 for k,z in act(broken)),'catalyst sign mutation')
    print('Cl^4 -> Omega PASS. Rational descent from Cl^8, all Laurent coefficients PASS. Wrong sign has pole.')


if __name__=='__main__':
    etale(1,1)
    etale(3,2)   # nonnormal extension of Q
    O = etale(2,-1)
    require(O==cl4(),'Cl^4 to Omega')
    rationalize(O)
    require(70**1250>2**7661 and 70**3125>2**19154,'decimal lower bounds')
    require(70**46<2**282 and 70**47>2**288,'crossing')
    print('integer thresholds PASS')
