"""CP-W2-125. Check the arithmetic normalizations of signed division."""
from cmath import exp, pi
from math import sqrt, log
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def verify():
    m=7
    D=229
    logmap={pow(3,j,m):j for j in range(m-1)}
    psi=lambda a: exp(2j*pi*logmap[a%m]/3)
    tau=sum(psi(k)*exp(2j*pi*k/m) for k in logmap)
    chi=1 if pow(m,(D-1)//2,D)==1 else -1
    W=chi*psi(D)*tau**2/m
    P=.3+.72j
    gamma=.67+.7j
    C=D*m*m
    t=.21
    lam=log(C)/3.17
    w=W*C**(-1j*t)*gamma.conjugate()/gamma
    z=exp(P-P.conjugate())/w
    direct=[.31-.5j,-.4+.8j,-.16+.33j]
    weights=[.5,.25,.125]
    check(abs(W-W.conjugate())>.1,'nonreal twist')
    for perturb in [0,.13j,-.23]:
        dual=[(u/(w*exp(-1j*j*lam))).conjugate()+(1+j)*perturb
              for j,u in enumerate(direct)]
        A=[u*exp(-P) for u in direct]
        B=[exp(-1j*j*lam)*(v*exp(-P)).conjugate() for j,v in enumerate(dual)]
        for norm in [weights,[1,0,0]]:
            Q=sum(h*(abs(a)**2+abs(b)**2) for h,a,b in zip(norm,A,B))
            r=2*sum(h*a.conjugate()*b for h,a,b in zip(norm,A,B))*z.conjugate()/Q
            q=sum(h*(abs(a)**2+abs(b)**2) for h,a,b in zip(norm,direct,dual))
            raw=2*w*sum(h*exp(-1j*j*lam)*(direct[j]*dual[j]).conjugate()
                        for j,h in enumerate(norm))/q
            loss=sum(h*abs(z*a-b)**2 for h,a,b in zip(norm,A,B))/Q
            check(abs(r-raw)<2e-14,'normalized signed quotient')
            check(abs(1-r.real-loss)<2e-14,'real loss')
            check(abs(1-r)**2<=2*loss+1e-13,'complex comparison')
            check((abs(r-1)<1e-12)==(perturb==0),'defect sensitivity')
    traces=[2,0,-1,(-1+sqrt(5))/2,(-1-sqrt(5))/2]
    V=[2,0,-1,2,2]
    sizes=[1,15,20,12,12]
    for a,b,mu in [(traces,traces,1),(V,V,2),(traces,V,0)]:
        check(abs(sum(x*y*h for x,y,h in zip(a,b,sizes))/60-mu)<1e-14,'prime means')
    print('non-real twisted root',W,'and signed quotients consistent')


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
        ('wrong base exponent','exp(P-P.conjugate())','exp(P.conjugate()-P)'),
        ('same shift orientation','exp(-1j*j*lam)*(v*','exp(1j*j*lam)*(v*'),
        ('forgot conjugation','(direct[j]*dual[j]).conjugate()','direct[j]*dual[j]'),
        ('virtual at one class','V=[2,0,-1,2,2]','V=[2,0,-1,2,-2]')])
    print('PASS CP-W2-125 finite controls')
