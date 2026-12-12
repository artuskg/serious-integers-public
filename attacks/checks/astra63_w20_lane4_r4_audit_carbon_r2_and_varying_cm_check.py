#!/usr/bin/env python3
"""Lane 4 R4: independent finite checks. Needs gp, SymPy, python-flint.
No imports from the research packet. Pass --selftest to run negative controls.
Inputs: degree-24 resolvent from c04; all local labels rebuilt from it.
This checks finite certificates, not the paper's general theorems.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import gcd, lcm, isqrt, ceil, log, comb, factorial
from subprocess import run
import sympy as S
from flint import acb, arb, ctx

ctx.prec = 160


def need(condition, label):
    if not condition:
        raise ValueError(label)


def gp(code):
    proc = run(['gp', '-q', '-f', '-s', '192M'], text=True, input=code+'\n',
               capture_output=True, check=True)
    need(not proc.stderr.strip(), proc.stderr[:300])
    return proc.stdout.strip().splitlines()


def spin():
    # The degree-24 action is faithful. lcm of cycle lengths is the order.
    # Do NOT use the naive factor pattern at a polynomial-index prime.
    code = r'''
T=y^24+2972*y^22+3679898*y^20+2481329692*y^18+997779208055*y^16+246219901803000*y^14+37074451731805836*y^12+3315658834283552088*y^10+171003187877081579135*y^8+4962585350273641552108*y^6+77292072790866840981626*y^4+584745841710788132226572*y^2+1641894516353373789906025;
disc=poldisc(T); bad=List(); forprime(p=2,300000,if(disc%p==0,listput(bad,p)));
nf=nfinit([T,Vec(bad)]);
{
forprime(p=2,300000,
 if(disc%p==0,
    my(dec=idealprimedec(nf,p));
    if(vecmax(apply(P->P.e,dec))!=if(p==41959,3,1),error("bad e"));
    print(p," ",lcm(apply(P->P.f,dec))),
    print(p," ",lcm(factormod(T,p,1)[,1]))));
}
'''
    orders = dict(tuple(map(int, line.split())) for line in gp(code))
    n, P = 300000, 41959
    need(list(orders) == list(S.primerange(2, n+1)), 'prime range')
    need([orders[p] for p in (2,3,5,11,29,101,479,P,207709)] ==
         [10,3,10,5,5,2,5,2,2], 'index primes')
    theta = {1:2,2:-2,3:-1,4:0,5:2,6:1,10:-2}
    a = [1]*(n+1)
    for p,order in orders.items():
        if p == P:
            a[P::P] = [0]*(n//P)
            continue
        t = theta[order]
        v, w, e = 1, t, p
        while e <= n:
            for k in range(e,n+1,e):
                if k % (p*e):
                    a[k] *= w
            v, w, e = w, t*w-v, e*p
    need(a[P] == a[2*P] == 0 and a[2] == -2 and a[4] == 3, 'Euler factors')
    u = 2*arb.pi()/P
    ans = 8*sum(j*a[j]*(j*u).bessel_k(0) for j in range(1,n+1) if a[j])/(P*arb(P).sqrt())
    z = (-u).exp()
    tail = 8*z**(n+1)*((n+1)-n*z)/(P*(1-z)**2)
    print('spin', len(orders), sha256(str(a[1:]).encode()).hexdigest(),
          '2T =', ans.str(24), 'tail <', tail.str(10), flush=True)
    need(abs(ans)-tail > arb('0.3842585') and abs(ans)+tail < arb('0.3842595'), 'real defect')


def modular():
    # Rational projector: intersect good-prime LEFT eigenspaces in mfbasis.
    rows = gp(r'''
levels=[11,14,15,21,30,33,37,38,42,46,57,66,70,78,102,110,114];
{
for(i=1,#levels,
 my(N=levels[i],M=mfinit([N,2],1),B=mfbasis(M),g=#B,t=max(40,mfsturm(M)),F=mfcoefs(M,t)[2..t+1,],Q=mathnf(F~)^(-1),G=mfinit([N,2],0),new=mfeigenbasis(G));
 if(denominator(F*Q~)!=1,error("basis"));
 for(j=1,#new,
  if(poldegree(new[j].mod)!=1,next);
  my(cf=lift(simplify(mfcoefs(new[j],t))),col=matsolve(F,Col(cf[2..t+1])),z=matsolve(Q~,col),V=matid(g));
  if(denominator(z)!=1||content(z)!=1,error("nonprimitive"));
  forprime(p=2,t,if(N%p && matsize(V)[2]>1,V=V*matker((mfheckemat(M,p)~-cf[p+1])*V)));
  if(matsize(V)[2]!=1,error("higher rank"));
  my(w=Q*V[,1]/(col~*V[,1]),m=denominator(w),ker=matkerint(Mat(m*w~)));
  if(w~*z!=1 || abs(matdet(concat(ker,z)))!=m,error("index"));
  print(N," ",g," ",cf[3]," ",m)))
}
''')
    data = [tuple(map(int,x.split())) for x in rows]
    result = {N: sorted(m for n,g,a,m in data if n==N) for N,_,_,_ in data}
    need(len(data)==29 and list(result.values()) == [
        [1],[1],[1],[1],[2],[3],[2,2],[2,6],[4],[5],[3,4,12],[4,4,20],
        [4],[40],[8,16,24],[4,20,28],[12,20,60]], 'Hecke index')
    print('exact modular indices',result)


def sextic():
    x,y,a,b,t,u = S.symbols('x y a b t u')
    f,g = x*x+x*y-y*y,x*x-x*y-y*y
    need(S.expand(f**3+g**3-2*x**6+2*y**6)==0,'sextic')
    pencil = S.diag(a+b,-a-b,-5*a,-b)
    pencil[0,1]=pencil[1,0]=(a-b)/2
    need(S.expand(pencil.det()+5*a*b*(5*a*a+6*a*b+5*b*b)/4)==0,'pencil')
    m=t+S.Rational(3,2); d=m*m-1; A=2*m*m-2*m+1; C=-m*m+3*m-1
    need(S.expand(A*A-A*d-d*d-C*C)==0 and S.cancel((C-d)/(A-2*d))==m,'param')
    W=25+40*t+u*t*t
    L=S.cancel((W*W-80*(A*A+A*d-d*d))/t**2)
    R=-200*u**3+10080*u**2-176000*u+1088000
    need(S.expand(4*(u*u-400)*L-(2*(u*u-400)*t+80*u-1600)**2+R)==0,'quartic')
    need(S.expand(R.subs(u,(3360-64*x)/200)-(x**3+325*x+4250)*Q(512,200)**2)==0,'model')
    need(-16*(4*325**3+27*4250**2)==-10**10,'minimality')
    rhs=lambda v:v**3+325*v+4250
    need(sum((rhs(i)-j*j)%3==0 for i,j in product(range(3), repeat=2))+1==4,'F3')
    need(rhs(-10)==0 and S.factor(x**3+325*x+4250)==(x+10)*(x**2-10*x+425),'two-torsion')
    need(S.expand((3*x*x+325)**2-4*(2*x-10)*rhs(x)-((x+10)**2-625)**2)==0,'halving')
    need(rhs(-35)<0 and isqrt(rhs(15))**2!=rhs(15),'no halves')
    # Dual two-isogeny obstructs the extra class 2. For even U set U=2r
    # and divide by 16 before reducing at 2.
    squares={0,1,4}
    for i,j in product(range(8),repeat=2):
        if i%2:
            need((2*i**4+60*i*i*j*j-800*j**4)%8 not in squares,'odd quartic')
        if j%2:
            need((2*i**4+15*i*i*j*j-50*j**4)%8 not in squares,'even quartic')
    # Integral division points in the shifted x-coordinate, with exact
    # four-doubling tests; compare log H with 512/18 and 512/2 via Arb.
    small=[]
    for h0 in range(1,1801):
        t0=h0*(h0*h0-30*h0+625)
        if isqrt(t0)**2!=t0: continue
        small.append(h0); r0=Q(h0)
        for _ in range(4):
            r0=(r0**2-625)**2/(4*r0*(r0**2-30*r0+625))
        ht=arb(max(r0.numerator,r0.denominator)).log()
        need(ht-arb(4000000000).log()/3 > arb(512)/18,'saturation lower')
        if h0==5: need(ht+arb(626**2).log()/3 < 256,'generator upper')
    need(small==[5,36,125] and arb(4000000000).log()/3+arb(1)/9<arb(1800).log(),'division list')
    P=(Q(-5),Q(50)); xx,yy=P; logs=[]
    for k in range(1,8):
        need(yy*yy==rhs(xx),'point')
        U=(3360-64*xx)/200; Z=512*yy/200
        tt=(Z-80*U+1600)/(2*(U*U-400)); h=tt+Q(3,2)
        W=25+40*tt+U*tt*tt
        v=[(2*h*h-2*h+1)/(h*h-1),Q(1),W/(20*(h*h-1)),(-h*h+3*h-1)/(h*h-1)]
        den=lcm(*(z.denominator for z in v)); v=[int(z*den) for z in v]
        need(gcd(*v)==1,'primitive')
        a,b,c,d=v
        need(5*c*c==a*a+a*b-b*b and d*d==a*a-a*b-b*b,'two quadrics')
        vals=[k0*z**6 for k0,z in zip((-2,2,125,1),v)]
        need(sum(vals)==0 and all(i+j!=0 for i,j in combinations(vals,2)),'pair')
        logs.append(round(log(max(map(abs,v))),4))
        slope=(3*xx*xx+325)/(2*yy) if k==1 else (yy-P[1])/(xx-P[0])
        xnew=slope*slope-xx-P[0]; xx,yy=xnew,slope*(xx-xnew)-yy
    print('sextic torsion C2; heights',logs)


def adams():
    # Compute all nine characters by symmetric powers, Galois and tensoring.
    # Pairs are in Z[phi].
    def add(x,y): return (x[0]+y[0], x[1]+y[1])
    def sub(x,y): return (x[0]-y[0], x[1]-y[1])
    def mul(x,y):
        a,b=x; c,d=y
        return (a*c+b*d, a*d+b*c+b*d)
    def bar(x): return (sum(x),-x[1])
    def red(x): return (x[0]+3*x[1])%5
    def norm(x): return mul(x,bar(x))[0]
    def dot(x,y):
        a,b=map(sum,zip(*(mul(mul(v,w),(k,0)) for v,w,k in zip(x,y,weights))))
        need(a%120==0 and not b, 'integrality')
        return a//120
    weights=(1,1,20,30,12,12,20,12,12)
    t=((2,0),(-2,0),(-1,0),(0,0),(-1,1),(0,-1),(1,0),(1,-1),(0,1))
    c=lambda n: ((n,0),)*9
    conj=lambda x: tuple(map(bar,x))
    times=lambda x,y:tuple(map(mul,x,y))
    minus=lambda x,y:tuple(map(sub,x,y))
    sym=[c(1),t]; psi=[c(2),t]
    for i in range(2,91):
        for F in [sym,psi]:
            F.append(minus(times(t,F[-1]),F[-2]))
    chars=[c(1),sym[2],conj(sym[2]),times(t,conj(t)),sym[4],t,conj(t),sym[3],sym[5]]
    need(all(dot(x,y)==int(i==j) for i,x in enumerate(chars) for j,y in enumerate(chars)),'characters')
    for x in chars:
        a=[c(1)]
        for k in range(1,x[0][0]+1):
            row=[]
            for j in range(9):
                w=(0,0)
                for ell in range(1,k+1):
                    b=x[t.index(psi[ell][j])]
                    w=(add if ell%2 else sub)(w,mul(b,a[k-ell][j]))
                need(all(i%k==0 for i in w),'Newton')
                row.append(tuple(i//k for i in w))
            a.append(tuple(row));need(min(dot(a[-1],v) for v in chars)>=0,'exterior positivity')
        need(a[-1]==c(1),'det')
    reps=(1,7,3,9,5,15)
    orbit={m:tuple(dot(psi[m],z) for z in chars[5:]) for m in reps}
    need(list(orbit.values())==[(1,0,0,0),(0,1,0,0),(-1,0,1,0),
                               (0,-1,1,0),(0,0,-1,1),(-1,-1,0,1)],'orbit')
    need(all(psi[j+30]==psi[j] for j in range(1,60,2)) and
         {psi[j] for j in range(1,30,2)}=={psi[j] for j in reps},'period')
    # Exhaust virtual spin characters with cyclic two-root determinant-one data.
    # Norm <=4 by |trace|<=2, hence coefficients in [-2,2].
    ok=set()
    for r in product(range(-2,3),repeat=4):
        if sum(v*v for v in r)>4: continue
        values=tuple(tuple(sum(b*h for b,h in zip(r,col)) for col in zip(*row)) for row in zip(*chars[5:]))
        if values[0]!=(2,0) or not all(v in t for v in values): continue
        if all(values[t.index(psi[k][j])]==psi[k][t.index(values[j])] for k in range(1,61) for j in range(9)):
            ok.add(r)
    need(ok==set(orbit.values()), 'spin exhaustion')
    for j,v in enumerate(t):
        need(red(v)==red(bar(v))==red(psi[5][j]),'residue')
        if v[1]: need(abs(norm(sub(v,psi[5][j])))==5,'sharpness')
        need(all(x%3==0 for x in sub(psi[3][j],bar(v))), 'mod 3 at good')
        for m in reps:
            need(sub(sym[4][t.index(psi[m][j])],sym[4][j])==
                 (6*int(j in (2,6) and m%3==0)+5*int(v[1]!=0 and m%5==0),0),'Sym4')
    print('odd spin',orbit)


def analytic():
    G=(arb(3)/4).gamma()**2; seed=G/arb.pi()**arb('1.5')
    z=(-arb(4)/5).exp()
    # t in [l,l+1), l>=64: sum 4000(l+1) exp(-4l/5).
    tail=4000*z**64*(65-64*z)/(1-z)**2
    need(tail < arb('1e-15') and abs(seed-arb('0.269676300594'))+tail<arb('1e-12'),'decoy')
    print('Gamma^2',G.str(16),'jet',(16*G/15).str(16),'central',seed.str(16),'outer',tail.str(10))


def contact(kind,k,n,high=False):
    # State is the order at 0, 1, infinity or half in z; normalized v(p)=1.
    # Accumulate the order of H^2 * product, then insert T/u and min(0,v(u)).
    d=Q(2*k if kind=='H' else k if kind=='mark' else 0)
    state={'H':'half','mark':'half','a':'0','b':'inf','c':'1'}[kind]
    t=Q(k)
    for j in range(n):
        vu=Q(0)
        if state=='half':
            vu=-t if high else t
            state,t=('inf' if high else '1'),4*t
        elif state=='inf':
            state='0'
        else:
            state,t='0',t/2
        vz=t if state=='0' else -t if state=='inf' else Q(0)
        if j+1==n:
            return ceil(d+vz/4-vu+min(0,vu))
        d+=min(Q(0),vz)-2*vu


def tower():
    u,z=S.symbols('u z'); phi=(1-u)**2/(2*(1+u*u)); h=1-u**4
    def dl(w,v): return S.diff(w,v)/(w*(1-w))
    need(S.cancel(dl(phi,u)-2*u*u*dl(h,u)/(1-2*phi))==0,'recursion')
    need(S.cancel(dl((1-2*z)**(-2),z)+(1-2*z)/(z*(1-z)))==0,'log base')
    for a,b,p,k in [(13,5,7,2),(2,3,13921,1)]:
        c=a+b; H=a+c
        D=5*H**8-4*H**4*(b**4-24*b*b*a*c+16*a*a*c*c)
        need(D%p**k==0 and D%p**(k+1)!=0,'mark norm')
    for n,k in product(range(1,11),range(1,80)):
        for kind in 'abc':
            need(contact(kind,k,n)==ceil(Q(k,2**(n+(1 if kind=='b' else 2)))), 'base credit')
        for kind,high in product(('H','mark'),(False,True)):
            got=contact(kind,k,n,high)
            expect=ceil(Q(k*(1+int(high and n>1)),2**(n-1))) - k*(kind=='mark')
            need(got==expect,'mark credit')
    print('KS mark 7, b=3^9, a=3^9, H valuation 9:',
          [[contact(kind,k,n-j) for n in (2,3,4)] for kind,k,j in
           [('mark',2,1),('b',9,0),('a',9,0),('H',9,0)]])


def mixed(scale=2, sign=-1, low=6, bracket=1, skew=False):
    # Construct the bracket from (matrix, column, centre) triples.
    I=S.eye(2); Z=S.zeros(2); O=S.zeros(2,1); e,f=I[:,0],I[:,1]
    L=[(A,O,0) for A in (I,S.Matrix([[0,1],[-1,0]]),S.diag(1,-1),S.Matrix([[0,1],[1,0]]))]
    L += [(Z,e,0),(Z,f,0),(Z,O,1)]
    def comm(a,b):
        A,v,r=a; B,w,s=b; X=A*B-B*A; y=A*w-B*v
        z=scale*(A.trace()*s-B.trace()*r)/2+bracket*v.row_join(w).det()
        return S.Matrix([X.trace()/2,(X[0,1]-X[1,0])/2,(X[0,0]-X[1,1])/2,
                         (X[0,1]+X[1,0])/2,*y,z])
    mats=[S.Matrix.hstack(*(comm(a,b) for b in L)) for a in L]
    if skew: mats[0][0,0]+=1
    for i,A in enumerate(mats):
        for j,B in enumerate(mats):
            need(A[:,j]==-B[:,i] and all(x.is_Integer for x in A[:,j]),'alternating')
            need(A*B-B*A==sum((c*M for c,M in zip(A[:,j],mats)),S.zeros(7)), 'Jacobi')
    K=S.Matrix(7,7,lambda i,j:(mats[i]*mats[j]).trace())
    H=mats[0]; J=mats[1]/2; I=S.eye(7)
    need(K==S.diag(6,-10,10,10,0,0,0),'Killing')
    need(H*(H-I)*(H-2*I)==S.zeros(7) and H[:,low]==2*I[:,low],'deg/low')
    need(K[:,0]==6*I[:,0] and all(M[:,6].is_zero_matrix for M in mats[1:4]), 'cen')
    need(J[:,6].is_zero_matrix and (J**3+J)[:,:4].is_zero_matrix,'Pure 0,2')
    need((K*(I+2*J**2))[1:4,1:4]==-10*S.eye(3) and (4*J**2+I)[:,4:6].is_zero_matrix,'Cartan')
    a,b=S.symbols('a b'); v=a*I[:,4]+b*I[:,5]
    need(sign*((a*mats[4]+b*mats[5])*J*v)[6]==(a*a+b*b)/2,'Riemann')
    M=I-S.I*J-H/2; B=S.Matrix.hstack(*M.T.nullspace())
    need(M.rank()==4 and B.rank()==3 and (M.T*B).is_zero_matrix,'transpose frame')
    C=[A[1:4,1:4] for A in mats[1:4]]; gamma=S.diag(1,-1,-1); W=C[0]/2; V=S.Matrix([0,1,S.I])
    need(S.Matrix(3,3,lambda i,j:(C[i]*C[j]).trace())==S.diag(-8,8,8),'K3')
    need(W*V==S.I*V and gamma*V==-V and all(gamma*A==gamma[i,i]*A*gamma for i,A in enumerate(C)), 'adjoint')


def lorentz():
    count=0
    for a in range(1,61):
        for b in range(-a,a+1):
            for c in range(a,103):
                if gcd(a,b,c)!=1: continue
                h=gcd(a+c,c-a,b); d=4*a*c-b*b; k=(a+c)//h
                need(h in (1,2) and k*k*h*h>=d and 2*k<=d//(h*h)+5,'Gauss')
                count+=1
    need((9**2-8**2-4**2, min(9,21-9))==(1,9),'level orbit')
    print('mixed frame rank 3; Gauss inequalities',count,'level 21 counterexample')


def cm_minor():
    # A small non-asymptotic rectangle over Q(i), M=11, S=3, m=4.
    M,S0,m=11,3,4
    def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    def pw(u,v,j):
        w=(1,0)
        for _ in range(j): w=mul(w,(u,v))
        return w
    rows=[]
    for u,v,j in product(range(m),range(1,m),range(S0)):
        vals=[]
        for r,s in product(range(M),range(S0)):
            e=comb(r,j)*factorial(j)
            vals.append(tuple(e*a for a in mul(pw(u,v,r-j),pw(u,-v,s))))
        rows.extend(zip(*vals))
    mat=S.Matrix(rows); n=M*S0; basis={}
    for i,row in enumerate(rows):
        w=list(row)
        for k in range(n):
            if not w[k]%M: continue
            if k not in basis:
                basis[k]=(i,[a*pow(w[k],-1,M)%M for a in w]);break
            w=[(a-w[k]*b)%M for a,b in zip(w,basis[k][1])]
    need(len(basis)==n,'rank')
    minor=mat.extract([basis[k][0] for k in range(n)],range(n)); D=abs(int(minor.det(method='domain-ge')))
    need(D%M!=0 and D>0,'nonzero minor')
    info={}
    for p in (3,7):
        tot=0
        for r,s in product(range(M),range(S0)):
            h=min(r//p,S0-1-s); tot+=h
            vec=sum(((-1)**i*comb(h,i)*mat[:,(r-p*i)*S0+s+i] for i in range(h+1)), S.zeros(len(rows),1))
            need(all(t%p**h==0 for t in vec),'ordinary derivative divisibility')
            need(any(t for t in vec), 'nonzero column')
        need(D%p**tot==0,'det divisibility'); info[p]=tot
    print('CM minor',n,'x',n,'inert divisors',info,'sha256',sha256(str(D).encode()).hexdigest())


def cm_budgets():
    # Integer units in O/cO; radicands in both congruence classes.
    for d in (-1,-2,-3,-5,-6,-7,-11,-23,-163):
        T,N=(1,(1-d)//4) if d%4==1 else (0,-d)
        for c in range(2,45):
            actual=sum(gcd(x*x+T*x*y+N*y*y,c)==1 for x,y in product(range(c), repeat=2))
            ratio=c
            for p in S.factorint(c):
                ratio=ratio//p*(p-int(S.kronecker_symbol(T*T-4*N,p)))
            phi=int(S.totient(c))
            need(actual==ratio*phi and ratio>=phi and 2*phi**2>=c,'Weber')
    for q in (3,4,7,8,11,23,163,10**14):
        for a in (24,25,80,200):
            M=q**a; s=M//64
            need((s-M//q**24)*100>=99*s, 'interior')
            upper=(2/M)*log(M*s)+2*(s/M)*log(M)+(1+s/M)*(log(2)+(log(M)+log(q))/2)
            need(upper<112*log(q) and .99*((1-1/M)*120*log(q)-6)>112*log(q),'prime budget')
    for g in range(1,20):
        need(4*(2*g)**(4*g)<=2**(10*g**4),'successive minima')
        need(g*(4*g+3)+g*(g-1)*(8*g+19)+5*g<=40*g**3,'mixed glue budget')
    print('CM budget: 387 unit counts; interpolation and descent checks')


def complements():
    # Primal lattice S = Z(1,0) + Z(1/m,1/m); projection to f^perp is
    # m times denser than its intersection. Distinguish both dual minima.
    for m in (2,3,12,20,60):
        T=S.Matrix([[1,S.Rational(1,m)],[0,S.Rational(1,m)]])
        G=S.diag(7,11)
        C=T.T*G*T
        need(C.det()==7*11/S.Integer(m)**2,'determinant glue')
        need(11*T[1,1]**2==11/S.Integer(m)**2,'quotient metric')
        rows=(G*T).inv()
        pair=rows*G*T[:,0]
        need(pair==S.Matrix([1,0]),'dual kernel')


def tower_balls():
    for a,b in ((2,3),(1,19683),(13,5)):
        c=a+b; H=a+c
        paths=[((acb(b)+2*acb(-a*c).sqrt())/H,acb(1),None)]
        for i in range(1,5):
            children=[]
            for u,D,prior in paths:
                z=1-u**4
                val=abs(D)*abs(z).sqrt().sqrt()*abs(u).max(arb(1))/abs(u)
                if prior is not None:
                    need(val>2*prior,'archimedean growth')
                if i<4:
                    for sign in (-1,1):
                        v=(1+sign*2*(z*(1-z)).sqrt())/(1-2*z)
                        children.append((v,D*(1-2*z)/(u*u),val))
            paths=children
    # One-bit dyadic allowance for odd k.
    for k in range(1,50,2):
        ex=[n+3+int(Q(3,2)+Q(k-7,2**(n+2))) for n in range(2,11)]
        need(all(b-a<=1 for a,b in zip(ex,ex[1:])), 'wild step')


def selftest():
    # Perturb executable identities upstream of the tests. A missing pattern,
    # syntax error, incidental exception or unchanged output is a failure.
    from inspect import getsource
    cases=[
        (sextic,'x*x+x*y-y*y','x*x+2*x*y-y*y','sextic'),
        (sextic,'-5*a,-b','-4*a,-b','pencil'),
        (sextic,'C=-m*m+3*m-1','C=-m*m+4*m-1','param'),
        (sextic,'W=25+40*t+u','W=25+39*t+u','quartic'),
        (sextic,'3360-64*x)','3361-64*x)','model'),
        (sextic,'rhs(-10)==0','rhs(-10)!=0','two-torsion'),
        (sextic,'(x+10)**2-625','(x+10)**2-624','halving'),
        (sextic,'range(1,1801)','range(1,125)','division list'),
        (sextic,'Q(-5),Q(50)','Q(-5),Q(49)','point'),
        (sextic,'Z=512*yy','Z=511*yy','two quadrics'),
        (sextic,'(-2,2,125,1)','(-2,2,124,1)','pair'),
        (adams,'x[0]+3*x[1]','x[0]+2*x[1]','residue'),
        (adams,'1,1,20,30,12','1,1,20,29,12','integrality'),
        (adams,'(0,0,-1,1)','(0,0,1,-1)','orbit'),
        (adams,'if sum(v*v for v in r)>4','if sum(v*v for v in r)>2','spin exhaustion'),
        (adams,'6*int(j in','5*int(j in','Sym4'),
        (analytic,"**arb('1.5')","**arb('0.5')",'decoy'),
        (tower,'2*u*u*dl(h,u)','u*u*dl(h,u)','recursion'),
        (tower,'+(1-2*z)/','-(1-2*z)/','log base'),
        (tower,'13,5,7,2','13,5,7,1','mark norm'),
        (tower,"1 if kind=='b' else 2","1 if kind=='b' else 1",'base credit'),
        (tower,"- k*(kind=='mark')","- 0*(kind=='mark')",'mark credit'),
        (tower_balls,'(1-2*z)/(u*u)','(1-2*z)/(2*u*u)','archimedean growth'),
        (complements,'7*11/S.Integer(m)**2','7*11/S.Integer(m)','determinant glue'),
        (complements,'11*T[1,1]**2','11/T[1,1]**2','quotient metric'),
        (complements,'S.Matrix([1,0])','S.Matrix([1,1])','dual kernel'),
        (mixed,'scale=2','scale=1','Jacobi'),
        (mixed,'sign=-1','sign=1','Riemann'),
        (mixed,'low=6','low=5','deg/low'),
        (mixed,'bracket=1','bracket=0','Riemann'),
        (mixed,'skew=False','skew=True','alternating'),
        (mixed,'diag(1,-1,-1)','diag(1,1,-1)','adjoint'),
        (mixed,'M=I-S.I*J-H/2','M=I-S.I*J-H','transpose frame'),
        (cm_minor,'pw(u,-v,s)','pw(u,v,0)','rank'),
        (cm_minor,'M,S0,m=11,3,4','M,S0,m=11,3,2','rank'),
        (cm_minor,'pw(u,-v,s)','pw(u,11-v,s)','ordinary derivative divisibility'),
        (cm_budgets,'p-int(S.kronecker_symbol','p+int(S.kronecker_symbol','Weber'),
        (cm_budgets,'s=M//64','s=M//4','prime budget')]
    for f,old,new,expected in cases:
        src=getsource(f)
        need(src.count(old)==1,old)
        env=dict(globals())
        exec(compile(src.replace(old,new),'<negative control>','exec'),env)
        try:
            env[f.__name__]()
        except ValueError as exc:
            need(str(exc)==expected,'wrong rejection: '+old+' '+str(exc))
        else:
            raise RuntimeError('survived: '+old)
    print('negative controls rejected',len(cases))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--selftest',action='store_true')
    args=ap.parse_args()
    sextic(); adams(); analytic(); tower(); mixed(); lorentz(); cm_minor(); cm_budgets()
    complements(); tower_balls()
    if args.selftest:
        selftest()
    modular(); spin()
    print('PASS lane 4 R4')
