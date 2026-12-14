"""CP-W2-122. Real quadratic norm transform, including two-adic units."""
from cmath import exp as cexp
from math import gcd, exp, pi, sqrt, lcm
from pathlib import Path

D=229


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def form(x,y):
    return x*x+x*y-57*y*y


def rem(poly,div):
    r=poly[:]
    for j in range(len(poly)-len(div),-1,-1):
        a=r[j+len(div)-1]
        for k,b in enumerate(div):
            r[j+k]-=a*b
    return r[:len(div)-1]


def cyclo(n):
    a=[0]*n+[1]
    a[0]=-1
    for d in range(1,n):
        if n%d==0:
            p=cyclo(d)
            c=[0]*(len(a)-len(p)+1)
            for j in range(len(c)-1,-1,-1):
                c[j]=a[j+len(p)-1]
                for k,b in enumerate(p):
                    a[j+k]-=c[j]*b
            a=c
    return a


def chi(m):
    return 1 if pow(m,(D-1)//2,D)==1 else -1


def exact(m,period,ch):
    # ch maps a unit to the numerator of its phase with denominator period.
    q=lcm(m,period)
    cycl=cyclo(q)
    tab=[(x,y,ch[form(x,y)%m]) for x in range(m) for y in range(m)
         if gcd(form(x,y),m)==1]
    for u,v in [(0,0),(1,0),(0,1),(3,5),(2,0),(3,0),(5,0),(5,-2)]:
        a=[0]*q
        for x,y,r in tab:
            freq=x*v+y*u+y*v
            a[(q//period*r+q//m*freq)%q]+=1
        norm=form(u,v)%m
        if norm in ch:
            for x,h in ch.items():
                for y,k in ch.items():
                    r=h+k+ch[D%m]-ch[norm]+ch[m-1]
                    a[(q//period*r+q//m*(x+y))%q]-=chi(m)
        check(not any(rem(a,cycl)),('norm Fourier',m,u,v))


def lattice():
    # Nonprincipal lattice P above 3, with omega=0 mod P.
    m=7
    z={pow(3,j,m):cexp(2j*pi*j/3) for j in range(6)}
    tau=sum(z[x]*cexp(2j*pi*x/m) for x in z)
    W=chi(m)*z[D%m]*tau*tau/m
    u=1.34/(m*sqrt(D))
    v=.53
    def theta(t,r,conj):
        total=0j
        for x in range(-195,196,3):
            for y in range(-32,33):
                X=x+y*(1+sqrt(D))/2
                Y=x+y*(1-sqrt(D))/2
                c=z.get(form(x,y)%m,0)*z[3].conjugate()
                if conj:
                    X,Y=Y,X
                    c=c.conjugate()
                total+=c*exp(-pi*t*(X*X*exp(r)+Y*Y*exp(-r))/3)
        return sqrt(t)*total
    # Conjugate ideal, norm 3. The reflected unit-coordinate is -v.
    left=theta(u,v,False)
    right=W*theta(1/(m*m*D*u),-v,True)
    check(abs(left)>1e-5 and abs(left-right)<1e-12,'lattice orientation')
    return abs(left-right)


def verify():
    check(form(7,1)==-1 and form(5,1)==-27 and form(6,1)==-15,
          'class relations')
    for m,g in [(5,2),(7,3),(9,2),(11,2),(25,2)]:
        d=sum(gcd(x,m)==1 for x in range(m))
        for h in [1,2]:
            exact(m,d,{pow(g,j,m):j*h%d for j in range(d)})
    exact(4,2,{1:0,3:1})
    for m in [8,16,32]:
        for h in [0,1]:
            p=m//4
            exact(m,p,{((-1)**a*pow(5,b,m))%m:(a*h*(p//2)+b)%p
                       for a in [0,1] for b in range(p)})
    exact(20,4,{x:(2*(x%4==3)+j)%4 for x in range(20) if gcd(x,20)==1
                for j in range(4) if pow(2,j,5)==x%5})
    print('nonprincipal lattice floating residual',lattice())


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
    verify()
    mutations('verify',[
        ('lost local parity','+ch[m-1]','+0'),
        ('lost different','+ch[D%m]','+0'),
        ('wrong trace form','freq=x*v+y*u+y*v','freq=x*v+y*u'),
        ('missing quadratic character','-=chi(m)','-=1'),
        ('wrong ideal orientation','X,Y=Y,X','X,Y=X,Y')])
    print('PASS CP-W2-122 finite controls')
