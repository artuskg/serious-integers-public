"""CP-W2-130. Cusp formula and periodic extraction with overlapping levels."""
from fractions import Fraction as Q
from math import gcd
from collections import Counter
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def mob(x):
    if x==1:
        return 1
    return -sum(mob(d) for d in range(1,x) if x%d==0)


def verify():
    for r,M in [(2,4),(6,4),(5,6),(9,12),(14,21)]:
        for a in range(r*M):
            if gcd(a,r)!=1:
                continue
            d0=pow(a,-1,r)
            rows={(d%M,((a*d-1)//r)%M) for d in range(d0,r*M,r)}
            check(len(rows)==M and rows=={(d,b) for d in range(M) for b in range(M)
                                          if (a*d-r*b)%M==1},'overlapping row congruences')
            d=d0+r*M
            b=(a*d-1)//r
            v=Q(4,23)
            x=Q(7,9)
            w=(x+Q(d,r))/v
            den=(r*x+d)**2+(r*v)**2
            real=((a*x+b)*(r*x+d)+a*r*v*v)/den
            check(real==Q(a,r)-w/(r*r*v*(1+w*w)),'displaced cusp phase')
            check(v/den==1/(r*r*v*(1+w*w)),'transformed height')
        # In the group ring, sum translations first as formal residues
        # before using their root-of-unity orthogonality.
        for n in [1,2,3,5,12,21,42]:
            direct=Counter()
            lifted=Counter()
            for a in range(r*M):
                if gcd(a,r)==1:
                    direct[(a%M,n*a%r)]+=1
            for j in range(1,r+1):
                if r%j:
                    continue
                i=r//j
                ell=j//gcd(j,M)
                for b in range(M):
                    row=Counter((n*i*(b+M*t))%r for t in range(j))
                    check((len(row)==1)==(n%ell==0),'exact residual period')
                    for s,c in row.items():
                        lifted[(i*b%M,s)]+=mob(i)*c
            check(all(lifted[k]==direct[k] for k in set(lifted)|set(direct)),
                  'full divisor reconstruction')
    print('cusp displacement and all-divisor periodic extraction passed')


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
        ('sign of cusp correction','Q(a,r)-w/','Q(a,r)+w/'),
        ('lost height factor','r*r*v*(1+w*w)),\'transformed','r*r*(1+w*w)),\'transformed'),
        ('ignore shared level factors','ell=j//gcd(j,M)','ell=j'),
        ('keep only one divisor','mob(i)*c','int(i==1)*c')])
    print('PASS CP-W2-130 finite controls')
