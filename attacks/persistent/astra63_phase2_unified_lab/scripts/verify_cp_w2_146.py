"""Primitive complementary residues using real interval arithmetic only."""
from pathlib import Path
from hashlib import sha256
import sys

source=Path(__file__).with_name("verify_cp_w2_145.py")
def check(ok,why):
    if not ok:
        raise AssertionError(why)

check(sha256(source.read_bytes()).hexdigest()=="7f61e526b52bdbda9b9735e6887dad875e14d2a7f9ce1d04395b3b25216a5d49","CP145 source")
from verify_cp_w2_145 import F,I,root,inputs,radius,data,zero,one,G,gcd,interval_controls


def mu(n):
    z=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p
            z=-z
            if n%p==0:
                return 0
    return z


def phi(n):
    return sum(gcd(a,n)==1 for a in range(1,n+1))


def kernels(m,N):
    U=[a for a in range(1,m) if gcd(a,m)==1]
    ds=[d for d in range(1,m+1) if m%d==0]
    W={d:F(mu(m//d)*phi(d),2) for d in ds}
    even={r:sum(W[d]*(((r+1)%d==0)+((r-1)%d==0)) for d in ds) for r in U}
    K={(sign,top):{} for sign in (1,-1) for top in (0,1)}
    for sign,top in K:
        for r in U:
            a0=zero
            for d in ds:
                if (d==m)!=top or W[d]==0:
                    continue
                g=sum((root((u+v)%m,m).r for u in U for v in U
                       if (N*u*v-sign*r)%d==0),zero)
                a0=a0+g*I.q(W[d]/m)
            K[sign,top][r]=a0
    return U,even,K


def evaluate(m,raw,idx,sgn,U,E,K):
    x=I.q(F(6,5))
    def vals(a,b):
        rad=radius(m,F(a,b),False)
        v=inputs(raw,idx,sgn,a)
        return {r:v[r].widen(rad) for r in U}
    A=vals(6,5)
    B=vals(5,6)
    den=zero
    cross={r:zero for r in U}
    for u in U:
        for v in U:
            den=den+(x*x*A[u]*A[v]+B[u]*B[v])*I.q(E[u*pow(v,-1,m)%m])
            t=u*v%m
            cross[t]=cross[t]+x*A[u]*B[v]*I.q(2)
    check(den.a>0,"energy by real inversion")
    ans={j:sum((cross[t]*row[t] for t in U),zero) for j,row in K.items()}
    return den,ans


def main(path):
    D=data(path)
    allrows={}
    for m in range(5,26,2):
        U,E,K=kernels(m,1762**2)
        for key,idx,sgn in [('A',0,1),('B',0,-1),('V',1,1),('Z',2,1),('ZB',2,-1)]:
            den,ans=evaluate(m,D[str(m)],idx,sgn,U,E,K)
            w=I.q(F(1,m*m))
            allrows.setdefault(key,[]).append((w*den,{j:w*b for j,b in ans.items()}))
    for key,row in allrows.items():
        den=sum((e for e,c in row),zero)
        ratios={j:sum((c[j] for e,c in row),zero)/den for j in K}
        totals=[ratios[1,1],ratios[-1,1],ratios[1,0],ratios[-1,0],
                ratios[1,1]+ratios[-1,1],sum(ratios.values(),zero)]
        bounds={'A':[(542005,542007),(467416,467418),(-1787,-1786),(-7637,-7636),(1009421,1009425),(999998,1000002)],
                'B':[(437218,437220),(610534,610537),(-26556,-26555),(-21200,-21199),(1047752,1047757),(999997,1000003)],
                'V':[(273060,273061),(360306,360308),(-16296,-16295),(-16763,-16762),(633367,633368),(600309,600311)],
                'Z':[(33200,33203),(343589,343592),(-6182,-6181),(1081,1082),(376790,376794),(371690,371694)],
                'ZB':[(-131810,-131808),(269384,269386),(-5998,-5997),(-10303,-10302),(137574,137578),(121274,121278)]}
        for t,(a,b) in zip(totals,bounds[key]):
            check(a*G<t.a*10**6<=t.b*10**6<b*G,"direct residue interval")
        print(key,[(t.a*10**6//G,-(-t.b*10**6//G)) for t in totals])
    return allrows


def focused():
    # A non-squarefree modulus, a squarefree composite, and both branch signs.
    U,E,K=kernels(9,1762**2)
    check(E[1]==2 and E[2]==-1,"primitive parity")
    for sign in (-1,1):
        for r in U:
            box=K[sign,0][r]
            check(-2**28<box.a<=0<=box.b<2**28,"noncoprime lift cancellation")
    u,e,k=kernels(15,1762**2)
    check(e[1]==2,"composite character mass")
    check(any(k[1,0][r].a>0 or k[1,0][r].b<0 for r in u),"proper divisors present")
    check(any(k[1,1][r].a>k[-1,1][r].b for r in u),"branch distinction")
    # Independent signed evaluation from exact conductor sums at one unit.
    for sign in (-1,1):
        t=2
        exact=zero
        for a in u:
            for b in u:
                q=1762**2*a*b-sign*t
                c=(8*int(q%15==0)-4*int(q%5==0)-2*int(q%3==0)+1)
                exact=exact+root(a+b,15).r*I.q(F(c,30))
        actual=k[sign,0][t]+k[sign,1][t]
        check(max(exact.a,actual.a)<=min(exact.b,actual.b),"signed CRT check")

# Controls

def mutations(entry, changes):
    source = Path(__file__).read_text().split('\n# Controls\n', 1)[0]
    for label, old, new in changes:
        if old == new or source.count(old) != 1:
            raise RuntimeError(('mutation anchor', label, source.count(old)))
        scope = {'__name__': 'altered', '__file__': __file__}
        exec(compile(source.replace(old, new), label, 'exec'), scope)
        try:
            scope[entry]()
        except AssertionError as error:
            print('Detected', label, 'by', error.args[0])
        else:
            raise RuntimeError(('undetected mutation', label))

if __name__=='__main__':
    interval_controls()
    focused()
    main(sys.argv[1])
    mutations('focused',[
        ('reverse hyperbola','N*u*v-sign*r','N*u*v+sign*r'),
        ('drop proper divisors','(d==m)!=top','d<m or (d==m)!=top'),
        ('wrong phase','(u+v)%m','(u-v)%m'),
        ('wrong conductor','k=kernels(15,1762**2)','k=kernels(15,1)'),
        ('drop parity projection','+((r-1)%d==0)','+0')
    ])
    print('PASS CP-W2-146 full complementary residues')
