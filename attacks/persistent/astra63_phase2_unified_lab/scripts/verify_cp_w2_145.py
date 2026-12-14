from itertools import product
from math import gcd,isqrt,prod
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import sys,json


def check(ok,reason):
    if not ok:
        raise AssertionError(reason)


def families(m):
    U=[j for j in range(1,m) if gcd(j,m)==1]
    T=len(U)
    gens=[]
    t=m
    for p in range(3,m+1,2):
        if t%p:
            continue
        d=1
        while t%p==0:
            d*=p
            t//=p
        ph=d-d//p
        for g in range(2,d):
            L={pow(g,k,d):k for k in range(ph)}
            if len(L)==ph:
                break
        check(len(L)==ph and 1 in L,"local generators")
        gens.append((d,ph,L))
    allrows=set()
    rows=[]
    for a in product(*[range(ph) for d,ph,L in gens]):
        E={u:sum(b*L[u%d]*(T//ph) for b,(d,ph,L) in zip(a,gens))%T for u in U}
        allrows.add(tuple(E.values()))
        check(all(E[u*v%m]==(E[u]+E[v])%T for u,v in product(U,repeat=2)),"row law")
        if E[m-1]!=0:
            continue
        if any(all(E[u]==0 for u in U if (u-1)%d==0) for d in range(1,m) if m%d==0):
            continue
        rows.append(E)
    check(len(allrows)==T,"full group")
    return U,T,rows


def data(path):
    raw=Path(path).read_bytes()
    check(sha256(raw).hexdigest()=="340395a51ddbd1c19935aa9e078372d87f8e7e7059aa50368021f74ad355a29b","residue digest")
    return json.loads(raw)


def error(m,x,cubic):
    a=F(628318,100000)*x/((16 if cubic else 1762)*m)
    N=12000 if cubic else 180000
    return F(1,2**60)+(850+16/a+2/(N*a*a))/3*F(1000,2718)**min(65,int(a*N))

from functools import lru_cache
from math import factorial

G=1<<144


class I:
    def __init__(self,a,b):
        self.a,self.b=a,b
        check(a<=b,"interval order")

    @staticmethod
    def q(v):
        v=F(v)
        return I((G*v).__floor__(),(G*v).__ceil__())

    def __add__(x,y):
        return I(x.a+y.a,x.b+y.b)

    def __neg__(x):
        return I(-x.b,-x.a)

    def __sub__(x,y):
        return x+-y

    def __mul__(x,y):
        vals=(x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b)
        return I(min(vals)//G,-(-max(vals)//G))

    def widen(x,e):
        return I(x.a-e,x.b+e)

    def square(x):
        bound=max(x.a*x.a,x.b*x.b)
        return I(0 if x.a<=0<=x.b else min(x.a*x.a,x.b*x.b)//G,-(-bound//G))

    def __truediv__(x,y):
        check(y.a>0,"positive divisor")
        return x*I(G*G//y.b,-(-G*G//y.a))


zero=I.q(0)
one=I.q(1)


class C:
    def __init__(self,r,i=zero):
        self.r,self.i=r,i

    def __add__(z,w):
        return C(z.r+w.r,z.i+w.i)

    def __sub__(z,w):
        return C(z.r-w.r,z.i-w.i)

    def __mul__(z,w):
        return C(z.r*w.r-z.i*w.i,z.r*w.i+z.i*w.r)

    def scale(z,u):
        return C(z.r*u,z.i*u)

    def conj(z):
        return C(z.r,-z.i)

    def sq(z):
        return z.r.square()+z.i.square()


def atan(q):
    check(q**81>G,"pi tail")
    return I.q(sum(F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(40))).widen(1)


PI=atan(5)*I.q(16)-atan(239)*I.q(4)


@lru_cache(None)
def root(a,b):
    a%=b
    if 2*a>b:
        a-=b
    t=PI*I.q(F(2*a,b))
    check(-4*G<t.a<=t.b<4*G and 4**101*G<factorial(101),"unit root tail")
    z=C(one)
    for j in range(100,0,-1):
        y=t*I.q(F(1,j))
        z=C(one-z.i*y,z.r*y)
    return C(z.r.widen(1),z.i.widen(1))


def phi(sign):
    s=isqrt(5*G*G)
    return (one+I(s,s+1)*I.q(sign))*I.q(F(1,2))


def inputs(raw,idx,embedding,x):
    t=phi(embedding)
    d=42*(1<<224)
    return [I.q(F(u,d))+I.q(F(v,d))*t for u,v in raw[str(x)][idx]]


def radius(m,x,cubic):
    e=error(m,x,cubic)
    r=I.q(e).b
    check(r-1<G*e<=r,'error ceiling')
    return r


def interval_controls():
    # Reference products are exact rationals in physical units.
    for a,b,c,d in [(1,1,1,1),(-1,-1,1,1),(-7,4,-5,9),
                    (-G-1,-G+2,-G-3,-G),(G,2*G,-3*G,4*G)]:
        out=I(a,b)*I(c,d)
        vals=[F(i,G)*F(j,G) for i in (a,b) for j in (c,d)]
        check(out.a<=G*min(vals)<out.a+1,'product floor')
        check(out.b-1<G*max(vals)<=out.b,'product ceiling')
    # Independently integrate the constant, linear and quadratic majorants.
    x=F(5,6)
    a=F(628318*5,100000*6*1762*25)
    t=180000*a
    check(21<t<22,'tail exponent bin')
    tail=F(500,1359)**21*(850+16/a+2/(a*t))/3
    e=error(25,x,False)
    check(e-F(1,2**60)==tail and F(3451,10**8)<e<F(3452,10**8),
          'tail plus mesh')
    r=radius(25,x,False)
    check(r-1<G*(tail+F(1,2**60))<=r,'tail applied')


def compute(raw,m):
    U,T,rows=families(m)
    out={}
    x=I.q(F(6,5))
    for key,idx,emb in [('A',0,1),('B',0,-1),('V',1,1),('Z',2,1),('ZB',2,-1),('S',3,1)]:
        cub=idx==3
        N=229 if cub else 1762**2
        chi=1 if not cub or pow(m,114,229)==1 else -1
        A=inputs(raw,idx,emb,6)
        B=inputs(raw,idx,emb,5)
        eA=radius(m,F(6,5),cub)
        eB=radius(m,F(5,6),cub)
        def apply(Z,e):
            v=sum((root(E[u],T).scale(Z[u]) for u in U),C(zero))
            box=C(v.r.widen(e),v.i.widen(e))
            for before,after in ((v.r,box.r),(v.i,box.i)):
                check(before.a-after.a==after.b-before.b==e,'coordinate inflation')
            return box
        vals=[]
        for E in rows:
            tau=sum((root(E[u],T)*root(u,m) for u in U),C(zero))
            W=(root(E[N%m],T)*tau*tau).scale(I.q(F(chi,m)))
            check(W.sq().a<=G<=W.sq().b and W.sq().b-W.sq().a<2**32,"Gauss unit")
            a=apply(A,eA).scale(x)
            b=apply(B,eB)
            den=a.sq()+b.sq()
            loss=(a-W*b.conj()).sq()
            check(den.a>4*G,"denominator lower bound")
            vals.append((loss,den,loss/den))
        out[key]=vals
    return out


def evaluate(path):
    D=data(path)
    block={}
    for m in range(5,26,2):
        ans=compute(D[str(m)],m)
        block[m]=ans
        print(m,len(ans['A']),end=' ')
        for key,v in ans.items():
            hi=max(r.b for l,d,r in v)
            mean=sum(r.a for l,d,r in v)//len(v)
            ratio=sum(l.a for l,d,r in v)*G//sum(d.b for l,d,r in v)
            if key in ('A','B','S'):
                check(hi*10**11<G,"actual signed phase")
                print(key,'%.2e'%(hi/G),end=' ')
            else:
                check(mean*500>G and ratio*500>G,"control loss")
                if m>=9:
                    check(5*mean>2*G and 30*ratio>G,"control window")
                print(key,'%.4f'%(mean/G),end=' ')
        print()
    for key in ('A','B','S','V','Z','ZB'):
        weights=[(F(1,m*m),l,d,r) for m in block for l,d,r in block[m][key]]
        mass=sum(w for w,l,d,r in weights)
        lo=sum(w*r.a for w,l,d,r in weights)/mass/G
        hi=sum(w*r.b for w,l,d,r in weights)/mass/G
        a=sum(w*l.a for w,l,d,r in weights)/sum(w*d.b for w,l,d,r in weights)
        b=sum(w*l.b for w,l,d,r in weights)/sum(w*d.a for w,l,d,r in weights)
        if key in ('A','B','S'):
            check(hi<F(1,10**13) and b<F(1,10**13),"aggregate true signed loss")
        else:
            h,k,u,v={'V':(790418,790420,399690,399691),
                     'Z':(759342,759344,628307,628308),
                     'ZB':(792592,792594,878723,878725)}[key]
            check(h<10**6*lo and 10**6*hi<k and u<10**6*a and 10**6*b<v,
                  "control signed intervals")
        print(key,'weighted loss *10^13',int(10**13*lo),int(10**13*hi)+1,
              'energy *10^13',int(10**13*a),int(10**13*b)+1)
    return block


def focused():
    d=data(sys.argv[1])
    for m in (7,9,15):
        z=compute(d[str(m)],m)
        for key in ('A','B','S'):
            check(z[key] and all(hi.b*10**11<G for l,den,hi in z[key]),
                  'nonreal arithmetic phase')

# Controls

def mutations(entry, changes):
    source = Path(__file__).read_text().split('\n# Controls\n', 1)[0]
    for label, old, new in changes:
        if old == new or source.count(old) != 1:
            raise RuntimeError(('mutation anchor', label, source.count(old)))
        scope = {'__name__': 'altered'}
        exec(compile(source.replace(old, new), label, 'exec'), scope)
        try:
            scope[entry]()
        except AssertionError as error:
            print('Detected', label, 'by', error.args[0])
        else:
            raise RuntimeError(('undetected mutation', label))

if __name__=='__main__':
    interval_controls()
    result=evaluate(sys.argv[1])
    check(sum(len(t['A']) for t in result.values())==52,'primitive parity coverage')
    mutations('focused',[
        ('wrong root sign','root(E[N%m],T)*tau*tau','root(E[N%m],T).conj()*tau*tau'),
        ('conjugate the Gauss square','*tau*tau).scale','*tau.conj()*tau.conj()).scale'),
        ('pair without conjugating','W*b.conj()','W*b'),
        ('omit conductor dilation','apply(A,eA).scale(x)','apply(A,eA)'),
        ('erase the dihedral determinant','not cub or pow(m,114,229)==1','True'),
        ('include induced rows','if any(all(E[u]','if False and any(all(E[u]')
    ])
    print('PASS CP-W2-145 signed quotients')
