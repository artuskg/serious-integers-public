#!/usr/bin/env python3
"""Standalone exact audit. Supply the SHA-pinned gzip tar as data, not source code.

Python 3.12, SymPy, NumPy, and PARI/GP (gp -fq). No network, bytecode,
extraction, archive imports or external receipts needed. Optional --tree checks
an already replayed directory against the original bytes. Default: all maths.
"""
import argparse
import ast
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
import json
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import subprocess
import tarfile

import numpy as np
import sympy as sp
from sympy.polys.rings import ring

if not __debug__:
    raise SystemExit('Assertions required')
ARCH = '1e6323e1e94399d6cd6970c7b6c7351ca3b96afa66b9e5a0694971256fc58d93'
RECORD = '4b95119cfbdd18291e47549029ebe41945488e24b5f3a13d6074100d11a1b8aa'
P, LIMIT = 41959, 400000
negatives = []


def reject(label, passes):
    if passes:
        raise AssertionError('mutation survived: ' + label)
    negatives.append(label)


def gp(commands):
    job = subprocess.run(['gp', '-fq', '-s', '96000000'], input=commands+'\n',
                         capture_output=True, text=True, check=True)
    if job.stderr.strip():
        raise ValueError(job.stderr[:1200])
    return job.stdout.splitlines()


def digest(data):
    return sha256(data).hexdigest()


def compare(tree, read, members):
    """Compare bytes, not a previous run's boolean verdict."""
    def command(row):
        return row['script'], tuple(row.get('arguments', []))
    old = set()
    for name in members:
        if name.startswith('replay_logs/') and name.endswith('/receipt.json'):
            for row in json.loads(read(name))['scripts']:
                assert row['exit_code'] == 0 and command(row) not in old
                assert digest(read(row['script'])) == row['script_sha256']
                assert digest(read(row['log'])) == row['log_sha256']
                old.add(command(row))
    fresh, = [p for p in (tree/'replay_logs').glob('*/receipt.json')
              if str(p.relative_to(tree)) not in members]
    data = json.loads(fresh.read_bytes())
    rows = data['scripts']
    assert len(old) == len(rows) == 62 and {command(r) for r in rows} == old
    for r in rows:
        assert not r['exit_code'] and digest(read(r['script'])) == r['script_sha256']
        for key in ['script', 'log']:
            assert digest((tree/r[key]).read_bytes()) == r[key+'_sha256']
    print('receipt', digest(fresh.read_bytes()), data['status'], data['elapsed_seconds'],
          len({c[0] for c in old}), 'distinct scripts')
    paths = [r['path'] for r in json.loads(read('logs/clean_replay_comparison.json'))['comparisons']]
    assert len(set(paths)) == len(paths) == 62
    changed = {n for n in members if read(n) != (tree/n).read_bytes()}
    print('in comparison:', sorted(changed.intersection(paths)), 'other changes:', sorted(changed-set(paths)))
    for n in sorted(changed):
        a, b = json.loads(read(n)), json.loads((tree/n).read_bytes())
        if n == 'FINAL_VERIFICATION_RECORD.json':
            assert a.pop('checked_utc') != b.pop('checked_utc')
        elif n == 'agents/a/integral_descent_results.json':
            print('version fields:', [(key,a.pop(key),b.pop(key)) for key in ('python','numpy')])
        elif n == 'output/elliptic_all_results.json':
            for v in (a,b):
                assert len(v['norms']) == 3
                for w in v['norms']:
                    assert w.pop('elapsed_seconds') > 0
        elif n == 'output/frey_oversampling_results.json':
            for v in (a,b):
                assert v.pop('elapsed_seconds') > 0
        assert a == b, n
    print('62 outputs:', len(set(paths)-changed), 'byte-identical; all original members compared')


def seed(read):
    # Work over ZZ in eight variables; verify the full identity, not only
    # a specialization or an equality in a field where all v_i are units.
    R,b,c,v1,v2,v3,d1,d2,d3 = ring('b,c,v1,v2,v3,d1,d2,d3', sp.ZZ)
    v = v1,v2,v3
    d = d1,d2,d3
    D = (b-1)*(b-c)*(c-1)
    symbols = dict(zip('b c v1 v2 v3 d1 d2 d3'.split(), R.gens))

    def poly(n, names):
        # Data-only expression grammar. In particular there is no call node.
        if isinstance(n, ast.Name):
            return names[n.id]
        if isinstance(n, ast.Constant) and type(n.value) is int:
            return R(n.value)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op,ast.USub):
            return -poly(n.operand,names)
        assert isinstance(n,ast.BinOp)
        x = poly(n.left,names)
        if isinstance(n.op,ast.Pow):
            assert 0 <= n.right.value <= 20
            return x**n.right.value
        y = poly(n.right,names)
        if isinstance(n.op,ast.Add): return x+y
        if isinstance(n.op,ast.Sub): return x-y
        assert isinstance(n.op,ast.Mult)
        return x*y

    def clear(n):
        if isinstance(n,ast.BinOp) and isinstance(n.op,(ast.Add,ast.Sub)):
            return clear(n.left) + (1 if isinstance(n.op,ast.Add) else -1)*clear(n.right)
        assert isinstance(n,ast.BinOp) and isinstance(n.op,ast.Div)
        return poly(n.left,symbols)*(128*D**4).exquo(poly(n.right,symbols))

    cert = read('agents/c/integral_tensor_general_identity.txt').decode().splitlines()
    A,B,S = [clear(ast.parse(line.split('=',1)[1],mode='eval').body) for line in cert]
    assert [len({m[2:] for m in term}) for term in [A,B,S]] == [44,55,35]
    # Interpolation scaled by D. Columns below correspond to (1,b,c).
    I2 = I1 = I0 = R.zero
    for x,y,z,w in [(R.one,b,c,v1),(b,1,c,v2),(c,1,b,v3)]:
        u = D.exquo((x-y)*(x-z))*x*w**2
        I2 += u
        I1 -= (y+z)*u
        I0 += y*z*u
    s,p = (1+b+c)*D-I2, b*c*D-I0   # 2D s, 4D p
    G = s**2-4*D*(I1+(b+c+b*c)*D)  # D^2 G
    diff = lambda f: sum(f.diff(x)*y for x,y in zip(v,d))
    ds,dp = diff(s),diff(p)
    lhs = 2*D**3*dp**3-D*p*s*dp*ds**2+2*D*p**2*ds**3
    rhs = G*A+diff(G)*B+D**2*prod(v)*S
    assert lhs == rhs
    table = json.loads(read('agents/c/general_integral_tensor_representative.json'))
    rebuilt, norms = R.zero, []
    for row in table:
        i,j = row['coordinate_exponents'], row['differential_exponents']
        assert row['denominator'] == '16*((B-A)*(B-C)*(C-A))**4'
        assert sum(i) in [0,2,4] and sum(j) == 3
        exp = ast.parse(row['numerator'],mode='eval').body
        num = poly(exp,dict(A=v1,B=b,C=c))
        assert all(sum(t)==15-sum(i) for t in num)
        norms.append(sum(abs(x) for x in num.values()))
        rebuilt += 8*poly(exp,dict(A=R.one,B=b,C=c))*prod(x**k for x,k in zip(v+d,i+j))
    assert len(table)==35 and max(norms)==3676 and rebuilt==S
    reject('flipped seed coefficient', lhs==rhs-2*D**2*prod(v)*S.leading_term())
    print('seed: 44+55+35, homogeneous lift, l1',max(norms),'nonzero coefficients on each side',len(lhs))


def descent():
    # Independent universal Q test: generic monic cubic, 8 formal evaluations
    # via interpolation in the coefficients (integer grid suffices here).
    markers = [-9,-5,-1,1,2,3,5,11]
    triples = []
    for T in combinations(markers,3):
        U = sorted(set(markers)-set(T))
        cross = prod(j-i for i in T for j in U)
        delta = prod(j-i for i,j in combinations(T,2))
        deriv = prod(i-j for i in T for j in markers if i!=j)
        assert abs(cross*delta**4) == abs(deriv*delta**2)
        triples.append((U,Q(1,cross)))
    for a,b,c in product(range(6),repeat=3):
        terms = [w*prod(j**3+a*j*j+b*j+c for j in U) for U,w in triples]
        assert sum(terms)==1
    reject('one Vandermonde sign',sum(terms)-2*terms[0]==1)
    def trace(m,i):
        f=m//gcd(m,i)
        return int(sp.mobius(f)*sp.totient(m)//sp.totient(f))
    deficits = set()
    for m in range(5,81):
        I = [i for i in range(1,m) if gcd(i,m)==1]
        if len(I)<4: continue
        primes = sp.factorint(m)
        u=m//prod(primes)
        assert trace(m,u)*(-1)**len(primes)==u
        for p,k in primes.items():
            q=p**(k-1); e=(p-1)*q; delta=k*e-q
            l=m//(q*p)
            def val(x):
                return gcd(abs(x),p**k) if x%l==0 else 0
            pair={(i,j):val(i-j) for i,j in combinations(I,2)}
            assert all(sum(val(i-j) for j in I if j!=i)==delta for i in I)
            S=max(pair[i,j]+pair[j,h]+pair[i,h] for i,j,h in combinations(I,3))
            assert S <= (2 if p==2 else 3)*q
            balance=(2*k+1)*e-2*delta-2*S
            if balance<0: deficits.add(p)
            assert balance+int(p in [2,3])*e >= 0
            if p==2:
                assert (2*k+2)*e-2*delta-2*S>=0
            else:
                assert 2*k*e+4*q-2*delta-2*S>=0
                assert 6*e-8*trace(q*p,q)+2*trace(q*p,2*q)==6*q*p
    for p in [2,3]: reject('omit valuation correction at '+str(p), p not in deficits)
    x=sp.Symbol('x'); phi=sp.cyclotomic_poly(11,x)
    rem=sp.rem(-x*sp.invert((1-x)**33,phi,x),phi,x)
    value=sum(rem.coeff(x,i)*trace(11,i) for i in range(10))
    assert value==sp.Rational(-239609931075,1331)
    reject('square conductor price on whole pole class',(121*value).is_integer)
    assert 16*11**3==21296 and 96*11**3==127776
    print('Vandermonde: 216 cubics; conductor scan 5..80; m=11 prices 21296,127776; trace',value)


def geometry():
    s,p,a,t,v,ds,dp,dt,dv,x = sp.symbols('s p a t v ds dp dt dv x')
    eq=x*(s-x)**2-4*p
    w=dp**3-p*s*dp*ds**2+2*p**2*ds**3
    zero=lambda f: sp.expand(f)==0
    assert zero(sp.resultant(eq,2*dp-x*(s-x)*ds,x)-8*w)
    assert zero(sp.discriminant(eq,x)-16*p*(s**3-27*p))
    z=t*dp-2*p*dt; b=t*ds-s*dt
    W=z**3+p*b**2*(2*p*ds-s*dp)
    assert zero(t*W-(t*z**3-p*s*z*b**2+2*p**2*b**3))
    assert zero(2*p*W.diff(dp)+s*W.diff(ds)+t*W.diff(dt))
    assert zero(((s-a)**2-4*s**3/(27*a))*27*a+(s-3*a)**2*(4*s-3*a))
    # Characteristic-three contact and first exceptional residue.
    r,L,U = sp.symbols('r L U')
    theta=w.subs({s:3*r,ds:3*ds})
    assert zero(theta.subs(dp,3*r**2*ds)-27*(r**3-p)*(r**3-2*p)*ds**3)
    assert sp.Poly(theta,dp,r,p,ds,modulus=3).as_expr()==dp**3
    reject('price 9 instead of 27', all(k%3==0 for k in sp.Poly(theta,dp,r,p,ds).coeffs()))
    assert zero(4*(r**3-a*((3*r-a)**2-v**2)/4)-(a*v**2+3*a*(r-a)**2+4*(r-a)**3))
    normals=sp.Matrix([[1,0,0],[0,1,0],[0,0,1],[a,a,4]])
    assert set(sp.factor(normals[list(I),:].det()**2) for I in combinations(range(4),3))=={1,16,a**2}
    # Two independent dyadic chart identities, including the fractional branch.
    C=a*((1-a*t)**2-v**2); G=4-27*t*C
    dc=C.diff(t)*dt+C.diff(v)*dv
    N=(t*dc-2*C*dt)**3-4*C*dc*dt**2
    tangent=N.subs({dt:G.diff(v),dv:-G.diff(t)},simultaneous=True)
    assert zero(tangent-v*G*157464*a**5*t**2*v**2*((a*t-1)**2-v**2)**2)
    u,z=sp.symbols('u z'); C=a*u*z; S=a+(u+z)/2; V=(z-u)/2
    dc=C*(U+L); dS=(u*U+z*L)/2
    coeff=[2*a*u-u**2,2*a*u+u**2-2*u*z,-2*a*z+2*u*z-z**2,-2*a*z+z**2]
    assert zero(dc**3-4*C*S*dc*dS**2+8*C**2*dS**3-V*C**2*sum(c*U**(3-i)*L**i for i,c in enumerate(coeff)))
    for r in range(1,21):
        assert sum(i*sp.binomial(r,i) for i in range(r+1))==r*2**(r-1)
    for r in range(3,70):
        for m in [r,r-1]:
            assert Q(m-3,2)+1 >= Q(r-2,3)
            if r>=10: assert Q(m-3,2)>=Q(r-9,3)
    # Nine constant branches and torsion exclusion, no rank oracle.
    roots=[207,343,493]; shifts=[u*u for u in roots]; y=prod(roots)
    assert y==35003493
    for (j,k),c in zip([(4,23),(7,21),(12,17)],roots):
        assert j*j+j*k+k*k==637
        for n in (j,k,j+k): assert n*n*(637-n*n)**2==144*c*c
    reject('positive roots in cubic',prod(-x for x in shifts)==y*y)
    for p0,want in [(29,32),(41,44)]:
        assert len({n%p0 for n in shifts})==3
        assert 1+sum(1+int(sp.legendre_symbol(prod(t0+i for i in shifts),p0)) for t0 in range(p0))==want
    slope=Q(sum(i*j for i,j in combinations(shifts,2)),2*y)
    x2=slope**2-sum(shifts); assert y+slope*x2!=0
    print('web, log, dyadic charts; E mod 29/41: 32/44, x(2P)',x2)


def subspace():
    t,v,a,x,b=sp.symbols('t v a x b')
    c=t*t+t+1; d=t*t*(t+1)**2/4
    s,p=c*v**2,d*v**6
    assert sp.expand(s**3-27*p-(t-1)**2*(2*t+1)**2*(t+2)**2*v**6/4)==0
    assert sp.expand(x*(s-x)**2-4*p-prod(x-q*q for q in [v,t*v,(t+1)*v]))==0
    F=(c*x*x-a)**2-4*d*x**6/a
    assert sp.cancel(sp.discriminant(F,x)-65536*a**5*d**3*(c**3-27*d)**2)==0
    A=t*(t+1)/b; B=c*c/(2*A); C=-2*c*a-B*B
    identity=sp.cancel(F.subs(a,-b*b)-(A*x**3+B*x)**2-C.subs(a,-b*b)*x*x-b**4)
    assert identity==0
    reject('wrong quadratic twist',sp.cancel(F.subs(a,b*b).coeff(x,6)-A**2)==0)
    assert 2*6*2==24 and 4**2*3**2==144 and 4**4*5**2*9==57600
    assert 2*2*2**2*36*15552==8957952<2**24 and 2*(14+3)*24==816
    assert 2*57600+10+5==115215 and 3*115215+72 < 350000 < 8*2**16
    print('rank 2/4: 24, 144, 816, 57600, 115215; sextic discriminant exact')


def modular():
    # Get eigenforms from the modular space itself, without curve labels.
    out=gp('E=mfeigenbasis(mfinit([37,2],0)); print(vector(#E,i,mfcoefs(E[i],12)))')
    a,b=sorted([r[1:] for r in json.loads(out[0])])
    assert a==[1,-2,-3,2,-2,6,-1,0,6,4,-5,-6] and b==[1,0,1,-2,0,0,-1,0,-2,0,3,-2]
    assert all((x-y)%2==0 for x,y in zip(a,b))
    V=[(y,(x-y)//2) for x,y in zip(a,b)]
    assert V[:2]==[(1,0),(0,-1)]
    # Ehrhart at dilation 2 of sum of [0,v_i] (translation integral).
    points=1+2*sum(gcd(*v) for v in V)+4*sum(abs(x*w-y*z) for (x,y),(z,w) in combinations(V,2))
    vec=np.array(list(product([-1,0,1],repeat=6)),dtype=np.int32)
    U=np.column_stack([np.repeat(vec,len(vec),axis=0),np.tile(vec,(len(vec),1))])
    imgs=U @ np.array(V,dtype=np.int32)
    S=set(map(tuple,imgs.tolist()))
    assert points==699 and len(S)==687
    assert sum(abs(x+y) for x,y in zip(a,b))==34 and sum(map(abs,b))==12
    assert {j for i,j in S if i==0}==set(range(-17,18))
    assert {i//2 for i,j in S if i+2*j==0}==set(range(-6,7))
    assert all((i,j) in S for i in range(-3,4) for j in range(-4,5))
    assert max(abs(x) for x,y in V)==3 and max(abs(y) for x,y in V)==4
    assert {(0,-17),(4,-21),(1,-1)}<=S and min(i+j for i,j in S)==-17
    reject('integer decomposition of the hole at height 1',(1,-18) in S)
    # Unit determinants on coordinates free after eliminating the first pivots.
    for mask,rank in [(np.all(imgs==0,axis=1),2),(U @ a==0,1),(U @ b==0,1)]:
        K=U[mask,rank:]; r=12-rank
        K=K[np.argsort(np.abs(K).sum(axis=1),kind='stable')]
        rows=[]
        for k in K:
            if sp.Matrix(rows+[k.tolist()]).rank()>len(rows): rows.append(k.tolist())
            if len(rows)==r: break
        assert abs(sp.Matrix(rows).det())==1
    print('N=37: 699/687; both axes, rounding box, hole and three unimodular bases')
    # Elliptic coefficient norms only, not higher-level form spaces.
    triples=[(121,48234496,55296),(15625,-48384,55296),(32761,32768,1456)]
    cmds=['e=ellinit([1,%s,0,%s,0]); print([ellglobalred(e)[1],vecsum(abs(ellan(e,%s)))])'
          % ((a+c-1)//4,a*c//16,m) for a,c,m in triples]
    norms=[json.loads(z) for z in gp('\n'.join(cmds))]
    assert norms==[[53130,2991530],[53130,3165104],[2534,14219]]
    assert [-(-m//u) for (_,u),m in zip(norms,[1579253760,3833856,49500])]==[528,2,4]
    gate=gp('e=ellinit([1,12058654,0,364773376,0]); v=abs(ellan(e,117683)); print([vecsum(v)-v[117683],vecsum(v)])')
    assert json.loads(gate[0])==[9181622,9182126]
    assert 4*171**2 < 117682 < 117683 <= 4*172**2 and 9181622*172 < 1579253760 <= 9182126*172
    print('elliptic coefficient norms',norms)


def chain():
    M,D,l=4096,1024,20
    H=1<<l; f=2*l+2
    qs=list(sp.primerange(M//4,M//2))[:f]
    labels=[i for i in range(2,M//2+1) if sp.mobius(i) and i not in qs][:D-f]
    assert len(labels)==D-f and qs[l+1]==1181
    # Generate each prime power separately, then take coprime products.
    coeff=np.zeros((D,M+1),dtype=np.int64); coeff[:,1]=1
    for p in sp.primerange(2,M+1):
        if p in qs:
            j=qs.index(p)
            coeff[1:,p]=int(j in (l,l+1,2*l+1))
            t,i=divmod(j,l+1); start=2+t*l
            if i: coeff[start+i-1,p]+=1
            if i<l: coeff[start+i,p]-=2
        else:
            coeff[f:,p]=[int(n%p==0) for n in labels]
        assert np.max(np.abs(coeff[:,p]))<=2
        h=p*p
        while h<=M:
            coeff[:,h]=coeff[:,p]*coeff[:,h//p]-p*coeff[:,h//p//p]; h*=p
    for n in range(2,M+1):
        fac=sp.factorint(n)
        if len(fac)>1:
            coeff[:,n]=prod(coeff[:,p**k] for p,k in fac.items())
        assert int(np.max(abs(coeff[:,n])))**2<=int(sp.divisor_count(n))**2*n
    rest=sorted(set(range(1,M+1))-set(qs))
    assert np.all(coeff[1:f,rest]==coeff[0,rest])
    assert np.all(coeff[0,qs]==0) and np.all(coeff[f:,qs]==coeff[1,qs])
    idx={m:f+i for i,m in enumerate(labels)}
    A=sp.Matrix(coeff[1:f,qs].tolist())
    minor=lambda j: abs(A[:,[i for i in range(f) if i!=j]].det(method='domain-ge'))
    assert (minor(l+1),minor(0))==(H,H+1)
    assert np.array_equal(coeff[f:,labels],np.array([[int(k%n==0) for n in labels] for k in labels]))
    assert np.all(coeff[0,labels]==0) and np.all(coeff[1:f,labels]==0)
    assert np.array_equal(1-coeff[:,1181]**2,np.eye(D,dtype=np.int64)[0])
    # Exact right inverse, scaled by H^2. Core in 42 dimensions, padding via
    # explicit divisor sums so no large dense product is needed.
    I=np.eye(f,dtype=np.int64)*H**2
    def back(i,end):
        r=[end]
        for j in reversed(range(i,i+l)):
            w=r[-1]-I[j]+I[1]; assert not np.any(w%2)
            r.append(w//2)
        return r[::-1]
    z=back(l+2,I[0]*0); y=back(2,I[1]-I[0]-z[0]); R=np.stack([I[0]]+y+z)
    assert np.abs(R).sum(1).max()==2*H**2 and 4*(f+1)*H**2<2**63
    partial=coeff[:,[1]+qs] @ R
    assert np.array_equal(partial[:f],I) and np.all(partial[f:]==I[1])
    mob={}
    for k in labels:
        mob[k]={idx.get(j,1):int(sp.mobius(k//j)) for j in sp.divisors(k)}
        assert all(j==1 or j in idx for j in sp.divisors(k))
        sums=Counter({1:1})
        for j in sp.divisors(k)[1:]: sums.update(mob[j])
        assert sums==Counter({idx[k]:1})
    assert max(map(len,mob.values()))==16
    # Primitive lift, optimal real distance, full kernel, deleted kernel.
    def witness(y0,z0,x):
        w=np.zeros(M+1,dtype=np.int64); w[1]=x
        w[qs]=[a*2**j for a in [y0,z0] for j in range(l+1)]
        assert max(map(abs,w)) < 2**42 and np.max(abs(coeff)) * (f+1)*2**42 < 2**63
        assert not np.any(coeff[1:] @ w) and coeff[0] @ w==x
        return w
    assert max(abs(witness(-1,1,-1)))==H and max(abs(witness(1,0,-H)))==H
    real=witness(-1,-1,2*H+1)
    real[[1,2,4]]=[1,H,-H]
    assert max(abs(real))==H and not np.any(coeff[1:] @ real) and coeff[0] @ real==2*H+1
    k=witness(H+1,-H,0); assert max(abs(k))==H*(H+1) and gcd(*k[qs])==1
    # Every remaining coordinate admits a small integral relation by Boolean
    # inversion on [1]+labels. Test all the residual columns simultaneously.
    free=sorted(set(rest)-set(labels)-{1})
    V=coeff[:,free]; correction=np.zeros((D,M-D-1),dtype=np.int64)
    assert V.shape[1]==M-D-1
    correction[0]=-V[0]
    for m in labels:
        correction[idx[m]]=-sum(u*V[j] for j,u in mob[m].items())
        assert not np.any(V[idx[m]]+correction[0]+sum(correction[idx[n]] for n in sp.divisors(m)[1:]))
    assert np.max(abs(correction))==105<H
    big=H*(H+1)
    assert Q(sum(abs(int(i)) for i in k),sum(int(i)**2 for i in k))==Q(3,2*big+1)
    assert (M-D-1)*int(np.max(abs(correction)))<big
    assert Q(abs(int(witness(-1,1,-1)[qs[l]])),big)==Q(1,H+1)
    assert np.all(coeff[:,4]==coeff[:,2]-2*coeff[:,1]) and np.all(coeff[:,9]==coeff[:,3]-3*coeff[:,1])
    assert np.all(coeff[idx[13],1:13]==coeff[0,1:13]) and coeff[idx[13],13]!=coeff[0,13]
    reject('nongap closure: 4+9', np.all(coeff[idx[13],1:14]==coeff[0,1:14]))
    reject('full polar candidate 1/H pairs primitively', k[qs[l]]==H)
    reject('drop last link cost',max(abs(witness(-1,1,-1)))<=H-1)
    print('chain',M,D,l,'max label',labels[-1],'residual frame max',int(np.max(abs(correction))),
          'D_f',Q(2*H+1,H),'polar full/deleted',Q(1,H*(H+1)),Q(1,H),'nongaps 4+9 -> gap 13')


def group():
    G=[(a,b,c,d) for a,b,c,d in product(range(5),repeat=4) if (a*d-b*c)%5==1]
    def mul(g,h):
        a,b,c,d=g; e,f,u,v=h
        return (a*e+b*u)%5,(a*f+b*v)%5,(c*e+d*u)%5,(c*f+d*v)%5
    def inv(g):
        a,b,c,d=g
        return d,-b%5,-c%5,a
    one=(1,0,0,1)
    def order(g):
        h=g
        for j in range(1,11):
            if h==one: return j
            h=mul(g,h)
        raise AssertionError
    O={g:order(g) for g in G}
    assert Counter(O.values())=={1:1,2:1,3:20,4:30,5:24,6:20,10:24}
    def induced(k):
        # Reconstruct the normalizer of a chosen C_k. On it exponentiate i.
        a=next(g for g in G if O[g]==k)
        H={one}; t=a
        while t!=one: H.add(t); t=mul(a,t)
        N=[g for g in G if mul(mul(g,a),inv(g)) in H]
        assert len(N)==4*k
        t=next(g for g in N if O[g]==4)
        values={}; w=one
        for j in range(4):
            for g in H: values[mul(w,g)]=j
            w=mul(w,t)
        assert all(values[mul(g,h)]==(values[g]+values[h])%4 for g in N for h in N)
        result={}
        for g in G:
            counts=Counter(values.get(mul(mul(inv(x),g),x)) for x in G)
            assert counts[1]==counts[3] and (counts[0]-counts[2])%len(N)==0
            result[g]=(counts[0]-counts[2])//len(N)
        return result
    V,F=induced(5),induced(3)
    assert all(V[g]=={1:6,2:-6,3:0,4:0,5:1,6:0,10:-1}[O[g]] for g in G)
    t={g:2*V[g]-F[g] for g in G}
    assert all(t[g]=={1:2,2:-2,3:-1,4:0,5:2,6:1,10:-2}[O[g]] for g in G)
    assert sum(x*x for x in t.values())==240
    defect=lambda g,h:t[g]*t[h]-t[mul(g,h)]-t[mul(g,inv(h))]
    pairs=Counter(defect(g,h) for g in G for h in G)
    assert max(map(abs,pairs))==5 and sum(n*r*r for r,n in pairs.items())==108000
    assert defect((1,1,0,1),(1,0,3,1))==5
    # Enumerate subgroups by closing a subgroup under one new generator.
    subs=[frozenset([one])]; seen=set(subs)
    for H in subs:
        todo=set(G)-H
        while todo:
            g=todo.pop(); K=set(H); queue=list(H)
            while queue:
                x=mul(queue.pop(),g)
                if x not in K:
                    coset={mul(x,h) for h in H}; K.update(coset); queue.extend(coset)
            todo.difference_update(mul(g,h) for h in H)
            K=frozenset(K)
            if K not in seen: seen.add(K); subs.append(K)
    assert len(subs)==76 and all(not defect(g,h) for H in subs if len(H)<120 for g in H for h in H)
    reject('global coherence from proper restrictions',max(map(abs,pairs))<=1)
    print('two inductions; 75 proper subgroups; defects',sorted(pairs.items()),'energy 15/2')


BINARY=[[-1112,3715,4712,-6438,37630],[-16659,-454,-42004,9732,-15159],
        [2316,20185,-31548,17031,-37018],[995,3581,-292,1610,-3258],[-166,-1483,1609,-1112,2146]]
x=sp.Symbol('x')
h=x**5-x**4-18*x**3-15*x**2+13*x+3


def local():
    H=sp.Poly(h,x)
    assert sp.isprime(P) and H.discriminant()==P**2 and H.count_roots(-sp.oo,sp.oo)==5
    assert sp.Poly(h,x,modulus=2).is_irreducible
    assert sp.Poly(h-x*(x+1)*(x**3+x*x+2*x+1),x,modulus=3).is_zero
    assert sp.Poly(x**3+x*x+2*x+1,x,modulus=3).is_irreducible
    power=[5]
    for k in range(1,9):
        power.append(-sum(H.nth(5-i)*power[k-i] for i in range(1,min(k,6))) - (k*H.nth(5-k) if k<=5 else 0))
    B=sp.Matrix(BINARY); T=sp.Matrix(5,5,lambda i,j:power[i+j])
    assert B.det()==P**4 and B.T*T*B==P**2*sp.eye(5)
    # Small quotient rings represented by coefficient vectors. At 2 lift
    # by exhaustive one-bit corrections; at P use the oriented Vandermonde
    # to get the last two roots instead of a local square-root oracle.
    def setup(poly,m):
        d=sp.degree(poly,x); d=int(d)
        co=[int(poly.coeff(x,i)) for i in range(d)]
        const=lambda j:(int(j)%m,)+(0,)*(d-1)
        def add(*args): return tuple(sum(u)%m for u in zip(*args))
        def scale(j,r): return tuple(int(j)*u%m for u in r)
        def times(a,b):
            w=[0]*(2*d-1)
            for i,t in enumerate(a):
                for j,u in enumerate(b): w[i+j]+=t*u
            for i in range(2*d-2,d-1,-1):
                for j in range(d): w[i-d+j]-=w[i]*co[j]
            return tuple(t%m for t in w[:d])
        def ev(pol,r):
            z=const(0)
            for k in sp.Poly(pol,x).all_coeffs(): z=add(times(z,r),const(k))
            return z
        def beta(roots):
            assert all(ev(h,r)==const(0) for r in roots)
            V=const(1)
            for r,s in combinations(roots,2): V=times(V,add(s,scale(-1,r)))
            if V==const(-P): roots=[roots[1],roots[0],*roots[2:]]
            else: assert V==const(P)
            M=[[ev(sum(B[k,j]*x**k for k in range(5)),r) for j in range(5)] for r in roots]
            out=add(const(P**2),*[scale(P,M[i][i]) for i in range(5)])
            for i,j in combinations(range(5),2):
                out=add(out,times(M[i][i],M[j][j]),scale(-1,times(M[i][j],M[j][i])))
            return out,V
        return const,add,scale,times,ev,beta
    c,add,scale,mul,ev,beta=setup(h,8)
    r=(0,1,0,0,0); roots=[]
    for i in range(5):
        z=tuple(t%2 for t in r)
        for n in [2,4]:
            trials=[add(z,scale(n,bit)) for bit in product([0,1],repeat=5)]
            z,=[a for a in trials if not any(t%(2*n) for t in ev(h,a))]
        roots.append(z); r=mul(r,r)
    w,o=beta(roots); assert w==(1,0,2,4,5) and o==c(-P)
    norm=c(1)
    for r in roots: norm=mul(norm,ev(sum(v*x**i for i,v in enumerate(w)),r))
    assert norm==c(5) and -P%8==1
    reject('dyadic sign flip: split norm', norm==c(1))
    # Divide by the lifted linear factors to obtain the ordinary cubic g.
    M=P**7
    def lift(r):
        for _ in range(3): r=(r-int(h.subs(x,r))*pow(int(h.diff(x).subs(x,r)),-1,M))%M
        assert h.subs(x,r)%M==0
        return r
    u,v=lift(-12190),lift(-16862)
    g=sp.div(h,(x-u)*(x-v),x)[0]
    g=sum(int(g.coeff(x,i)%M)*x**i for i in range(4))
    assert sp.discriminant(g,x)%P**2==0 and sp.discriminant(g,x)%P**3!=0
    assert g.subs(x,-4302)%P==0 and g.subs(x,-4302)%P**2!=0
    ratio=P*sp.invert(sp.diff(g,x),g,x)/((v-u)*g.subs(x,u)*g.subs(x,v))
    m=P**3
    def mod(t):
        a,b=map(int,sp.fraction(t)); return a*pow(b,-1,m)%m
    c,add,scale,mul,ev,beta=setup(g,m)
    delta=tuple(mod(sp.expand(ratio).coeff(x,i)) for i in range(3))
    r=(0,1,0); t=add(c(-g.coeff(x,2)),scale(-1,r))
    w,o=beta([c(u),c(v),r,scale((m+1)//2,add(t,scale(-1,delta))),scale((m+1)//2,add(t,delta))])
    shift=-g.coeff(x,2)*pow(3,-1,m)%m
    wp=sp.expand(sum(z*(x+shift)**i for i,z in enumerate(w)))
    b0,b1,b2=[int(wp.coeff(x,i)%m) for i in range(3)]
    assert b0%P**2==b1%P**2==b2%P==0 and b2//P%P!=0
    b=int(g.subs(x,shift)%m)//P%P
    unit=-b2//P*pow(b,-2,P)%P
    assert (b,unit)==(5701,6609) and sp.legendre_symbol(unit,P)==-1
    print('Spin Gram; local 2 norm 5; local P residues',b0//P**2,b1//P**2,b2//P%P,'valuation 5 -> 8, unit',unit)


def primitive(read):
    # Independent integer polynomial proof via split primes. The SO(5)
    # bound beta <= 16 P^2 bounds every elementary symmetric function.
    start='B=['+';'.join(','.join(map(str,row)) for row in BINARY)+'];\n'
    code=r'''
h=x^5-x^4-18*x^3-15*x^2+13*x+3; P=41959; got=0;
splitvalues(p,v)={
 my(T=matrix(5,5,i,j,v[i]^(j-1)),c,b,Y=List()); c=matdet(T);
 for(k=0,119,b=numtoperm(5,k);if(permsign(b)*c!=P,next);
   listput(Y,lift(matdet(P*matid(5)+matrix(5,5,i,j,T[b[i],j])*B)/(2*P^3))));
 print([p,Vec(Y)])
};
forprime(p=10^13,10^13+10^6,v=polrootsmod(h,p);if(#v==5,splitvalues(p,v);got++;if(got==50,break)))
'''
    src=json.loads(read('output/binary_primitive_polynomial_results.json'))
    B=src['beta_polynomial_coefficients_ascending']
    A=src['binary_primitive_polynomial_coefficients_ascending']
    bound=(1+16*P**2)**60
    assert len(B)==61 and max(map(abs,B))<=bound
    primes=set()
    for line in gp(start+code):
        p,Y=json.loads(line)
        assert len(Y)==len(set(Y))==60 and 0 not in Y and sp.isprime(p)
        primes.add(p); poly=[1]
        for t in Y:
            poly=[(a-t*b)%p for a,b in zip([0]+poly,poly+[0])]
        assert poly==[u%p for u in B]
    assert len(primes)==50 and prod(primes)>2*bound
    assert len(A)==121 and A[1::2]==[0]*60 and A[::2]==[z*(-P)**(60-i) for i,z in enumerate(B)]
    reject('change constant term modulo split prime', (B[0]+1)%p==poly[0])
    print('60 distinct conjugates; CRT bits',prod(primes).bit_length(),'bound bits',bound.bit_length(),'degree 120')


def frobenius(read):
    # Independent determinant test: for g=NB/P, det(I+g)=2 beta/P^2;
    # -2 det(P I+NB) = (-P beta)*(2P)^2. Always use a nonvanishing chart.
    start='B=['+';'.join(','.join(map(str,row)) for row in BINARY)+'];\n'
    code=r'''
h=x^5-x^4-18*x^3-15*x^2+13*x+3; P=41959;
traces(p)={
 my(F=factormod(h,p)[,1],d=poldegree(F[#F]),v,T,u,c,W,b=[2,1,3,4,5],e);
 if(d==2,return([p,0,0,0]));
 if(d==1,v=vector(5,i,-polcoef(F[i],0)),u=ffgen(F[#F],'t);v=concat(vector(d,j,u^(p^(j-1))),vector(5-d,i,-polcoef(F[i],0)+0*u)));
 T=matrix(5,5,i,j,v[i]^(j-1)); c=matdet(T); if(c==-P,T=matrix(5,5,i,j,T[b[i],j]));
 if(matdet(T)!=P,error("orientation ",p));
 for(k=0,119,b=numtoperm(5,k);if(permsign(b)<0,next);
   W=-2*matdet(P*matid(5)+matrix(5,5,i,j,T[b[i],j])*B); if(W!=0,break));
 if(W==0,error("no chart ",p));e=2*issquare(W)-1;
 if(d==1,return([p,2*e,0,2*e])); if(d==3,return([p,-e,0,-e]));
 if(d!=5,error("type"));if(c==P,return([p,-e,e,2*e]),return([p,0,-e,2*e]))
};
forprime(p=3,400000,if(p!=P,print(traces(p))))
'''
    tr={2:(0,1,-2),P:(0,0,0)}
    for row in gp(start+code):
        p,a,b,c=json.loads(row); tr[p]=(a,b,c)
    assert sorted(tr)==list(sp.primerange(LIMIT+1)) and len(tr)==33860
    # Pair arithmetic in Z[phi], independent prime-power tables then products.
    def mul(a,b):
        x,y,z=a; t,u,v=b
        return (x*t+y*u,x*u+y*t+y*u,z*v)
    one=(1,0,1); A=[None]*(LIMIT+1); A[1]=one
    for p,s in tr.items():
        j=p; last,cur=one,s
        while j<=LIMIT:
            A[j]=cur
            last,cur=cur,tuple(x-y for x,y in zip(mul(cur,s),last)) if p!=P else (0,0,0)
            j*=p
    # Build the remaining composites in increasing order, removing *all*
    # powers of their smallest prime.
    sieve=[0]*(LIMIT+1)
    for p in sorted(tr,reverse=True):
        for n in range(p,LIMIT+1,p): sieve[n]=p
    for n in range(2,LIMIT+1):
        if A[n] is None:
            p=sieve[n]; k=n
            while k%p==0: k//=p
            A[n]=mul(A[k],A[n//k])
    src=json.loads(read('agents/b/deep_phase/actual_binary_euler_prefix_400000_results.json'))
    actual,virt=src['all_actual_coefficients'],src['all_virtual_theta_star_coefficients']
    assert len(actual)==len(virt)==LIMIT
    assert all((a,b,z)==(*r,v[0]) and v[1]==0 for (a,b,z),r,v in zip(A[1:],actual,virt))
    assert tuple(map(sum,zip(*(mul(t,t) for t in A[1:]))))[:2]==(401143,195406)
    reject('ramified prime with nonzero trace',A[P]==(1,0,1))
    print('determinant characters: 33860 primes, 400000 triples, Z[phi] square sum matched')
    return A[1:]


# Integer directed enclosure: endpoints in units 2^-256, including every
# exponential, reciprocal and Horner step. No binary/decimal float estimates.
BITS=256
UNIT=1<<BITS


class Ball:
    def __init__(self,l,h=None):
        self.l=l; self.h=l if h is None else h
        assert type(self.l) is int and type(self.h) is int and self.l<=self.h

    @staticmethod
    def of(x):
        if isinstance(x,Ball): return x
        t=Q(x)*UNIT
        return Ball(t.numerator//t.denominator,-(-t.numerator//t.denominator))

    def __neg__(self): return Ball(-self.h,-self.l)
    def __add__(self,x):
        x=Ball.of(x); return Ball(self.l+x.l,self.h+x.h)
    __radd__=__add__
    def __sub__(self,x): return self+(-x)
    def __rsub__(self,x): return -self+x
    def __mul__(self,x):
        x=Ball.of(x)
        a=(self.l*x.l,self.l*x.h,self.h*x.l,self.h*x.h)
        return Ball(min(a)>>BITS,-(-max(a)>>BITS))
    __rmul__=__mul__
    def inv(self):
        assert self.l>0
        return Ball(UNIT**2//self.h,-(-UNIT**2//self.l))
    def __truediv__(self,x): return self*Ball.of(x).inv()
    def __pow__(self,n):
        if n==0: return Ball(UNIT)
        t=self**(n//2)
        return t*t*self if n%2 else t*t
    def contained(self,l,h): return Q(l)*UNIT<=self.l<=self.h<=Q(h)*UNIT
    def widen(self,r): return Ball(self.l-r.h,self.h+r.h)
    def decimal(self,d):
        def fmt(v):
            t=str(abs(v)).zfill(d+1)
            return ('-' if v<0 else '')+t[:-d]+'.'+t[-d:]
        return fmt(self.l*10**d//UNIT),fmt(-(-self.h*10**d//UNIT))


def exp(a):
    a=Ball.of(a); assert a.contained(0,256)
    t=a/256; term=y=Ball(UNIT)
    for j in range(1,61):
        term=term*t/j; y+=term
    return Ball(y.l,y.h+Ball.of(Q(2,factorial(61))).h)**256


def root(n):
    a=isqrt(n*UNIT**2)
    return Ball(a,a+1)


def pi_interval():
    def atan(k):
        t=sum(Q((-1)**j,k**(2*j+1)*(2*j+1)) for j in range(64))
        return Ball(Ball.of(t).l,Ball.of(t+Q(1,129*k**129)).h)
    return 16*atan(5)-4*atan(239)


def horner(row,N,q):
    l=h=0; lo,hi=q.l,q.h
    for i in range(N-1,-1,-1):
        t=row[i]; l+=t; h+=t
        l=(l*(hi if l<0 else lo))>>BITS
        h=-((-h*(lo if h<0 else hi))>>BITS)
    return Ball(l,h)


def fricke(A):
    pi=pi_interval(); y=Ball.of(Q(1,P)); phi=(1+root(5))/2
    assert pi.contained('3.14159','3.14160')
    J=174; step=Q(1,12)
    rows=[[n*t[i]*UNIT for n,t in enumerate(A,1)] for i in (0,1,2)]
    sums=[Ball(0)]*3; count=0
    for j in range(J+1):
        a=exp(step*j); b=pi*y*(a+a.inv()); q=exp(b).inv()
        N=min(LIMIT,(120*UNIT)//b.l)
        assert N==LIMIT or (N+1)*b.l>120*UNIT
        for i,row in enumerate(rows):
            value=horner(row,N,q)
            sums[i]+=value if j else value/2
        count+=N
    factor=4*y*root(P).inv()*step
    # Bounds apply to each whole character, not the Z[phi] coordinates.
    t=exp(2*pi*y).inv()
    tail=4*y*t**(LIMIT+1)*((LIMIT+1)*(1-t).inv()+t/(1-t)**2)
    r=exp(pi*y).inv()
    trap=12*y*r/(1-r)**2/(exp(24*pi)-1)
    u=pi*y*exp((J+1)*step); R=exp(u).inv()
    grid=factor*2*R*(1+R)/(1-R)**3/(1-exp(u*step).inv())
    drop=factor*(J+1)*2*LIMIT**3*exp(120).inv()
    error=tail+trap+grid+drop
    assert tail.contained(0,'2.509479362321e-21') and error.contained(0,'2.51e-21')
    print('directed fixed-point terms per channel',count,'error x 10^21', (error*10**21).decimal(15))
    results=[(factor*z).widen(error) for z in [sums[0]+phi*sums[1],sums[0]+(1-phi)*sums[1],sums[2]]]
    for v in results[:2]:
        assert v.contained('-2.536e-21','2.536e-21') and v.l<0<v.h
    t=results[2]; S=2*root(P)*t
    assert t.contained('0.1921294476304863850766','0.1921294476304863850818')
    assert S.contained('78.7111929132040383906483','78.7111929132040383927261')
    reject('residue-free virtual Fricke',t.l<=0<=t.h)
    reject('one instead of two verticals',(S/2).contained(77,80))
    print('T',t.decimal(25),'S',S.decimal(25))
    return S


def contour():
    def jensen(u,v,target):
        a=b=1; k=0
        while a<b*target: a*=u; b*=v; k+=1
        assert a//u<(b//v)*target<=b*target<=a
        return k
    n=50000
    M=lambda t:2**30*P**24*(t+12)**40
    K=lambda t:jensen(5,4,1024*M(t))
    k=K(n)
    reject('Jensen 3208', 5**3208 >= 4**3208*1024*M(n))
    assert k==K(n+1)==3209
    A=144*2**186*P**34*(n+1)**3*(n+8)**48*M(n)**14*(32*k)**k
    tail=lambda n:1152*P**2*(n+2)**3
    assert (A+tail(n)).bit_length()==69256 and 3*n//2-69256==5744
    assert (2*n+3)*K(n+1)==320909627
    # Alternative strip and integrated distance argument described in report.
    n=3000
    M=lambda t:2**20*P**12*(t+12)**20
    K=lambda t:jensen(3,2,2**16*M(t))
    k=K(n)
    A=144*2**88*P**18*(n+1)**3*(n+8)**24*M(n)**3*2**(5*k)
    bits=(A+tail(n)).bit_length()
    assert bits==5850<2*n and 1+Q(1,4)<Q(6,5)**2 and 9+2*Q(6,5)<4*3
    assert Q(3,2)**2+Q(5,4)**2<4 and 1200*Q(5,2)==n and k==772 and 2401*k==1853572
    assert sum(Q(3,2)**i/factorial(i) for i in range(4))>4
    print('original box: 3209, 69256 bits, 320909627; strengthened box:',n+1,
          'K',k,'bit length',bits,'saving',2*n-bits,'cover',2401*k)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('--tree',type=Path,help='fresh replay root with exactly one additional receipt')
    parser.add_argument('--part',choices=['all','geometry','lifting','analytic','receipt'],default='all')
    args=parser.parse_args()
    assert args.part!='receipt' or args.tree
    assert digest(args.archive.read_bytes())==ARCH
    with tarfile.open(args.archive) as tf:
        m={a.name.split('/',1)[1]:tf.extractfile(a).read() for a in tf}
    read=m.__getitem__
    assert len(m)==378 and digest(read('FINAL_VERIFICATION_RECORD.json'))==RECORD
    if args.tree: compare(args.tree,read,set(m))
    if args.part in ['all','geometry']:
        seed(read); descent(); geometry(); subspace()
    if args.part in ['all','lifting']:
        modular(); chain()
    if args.part in ['all','analytic']:
        group(); local(); primitive(read); fricke(frobenius(read)); contour()
    print('PASS',args.part,len(negatives),'mutation controls:', '; '.join(negatives))


if __name__=='__main__':
    main()
