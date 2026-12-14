"""CP-W2-127. Reciprocal weights in the signed support tensor."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def verify():
    # q^8 models p. Exact rational floors, independent of primality.
    local=[]
    for q,z in [(2,Q(1,5)),(5,Q(1,100)),(7,Q(1,21)),(11,Q(1,91))]:
        p=q**8
        X=Q(5)
        ep=min(Q(1),X*z)
        w=(ep+Q(1,q*q))/64
        check(0<w<=Q(1,16),'admissible support weight')
        b=(ep**2/p+Q(1,p**3))/w
        check(b<=64*(ep/p+Q(1,q**22)),'rescaled singleton cost')
        pair=Q(1,q**4)/w
        check(pair<=Q(64,q*q),'rescaled double cost')
        # Use rational examples of actual s to check the tensor factorization.
        s=Q(1,4*q)
        local.append((s,(Q(2),Q(1,q),Q(2,q),Q(1,q**4))))
    v=list(product([0,1],repeat=len(local)))
    for I,J in product(v,repeat=2):
        h=prod((1+i+2*j) for i,j in zip(I,J))
        val=h
        orig=h
        for (s,e),i,j in zip(local,I,J):
            val*=s**i*s**j*e[2*i+j]/s**(i+j)
            orig*=e[2*i+j]
        check(val==orig,'two norm vectors rescaled')
    # A broad frequency probes log bands between X^-1 and one.
    for k in [2,7,18]:
        x=2**k
        xs=[Q(1,2**j) for j in range(1,3*k)]
        loss=sum(min(Q(1),x*t)**2/min(Q(1),x*t) for t in xs)
        constant=sum(min(Q(1),x*t)**2/t for t in xs)
        check(k<=loss<k+1 and constant>=x,'frequency dependent support')
    print('exact rescaling, paired norm cost and logarithmic band growth checked')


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
        ('discard both norm weights','/s**(i+j)','/s**i'),
        ('fixed small-frequency optimizer','w=(ep+','w=(z+'),
        ('miss paired power','Q(1,q**4)/w','Q(1,q**4)/w**2'),
        ('freeze high frequency','**2/min(Q(1),x*t)','**2/t')])
    print('PASS CP-W2-127 finite controls')
