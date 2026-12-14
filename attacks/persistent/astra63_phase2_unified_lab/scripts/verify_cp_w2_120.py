"""CP-W2-120. Exact composite congruence, conductor and energy controls."""
from collections import Counter
from math import gcd
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def divisors(m):
    return [j for j in range(1,m+1) if m%j==0]


def units(m):
    return [x for x in range(m) if gcd(x,m)==1]


def mob(m):
    return 1 if m==1 else -sum(mob(d) for d in divisors(m)[:-1])


def quotient(a,b):
    p=a[:]
    out=[0]*(len(a)+1-len(b))
    for i in range(len(out)-1,-1,-1):
        u=p[i+len(b)-1]
        out[i]=u
        for j,c in enumerate(b):
            p[i+j]-=u*c
    return out,p


def verify():
    cycl={}
    lost=False
    for m in range(1,43):
        D=divisors(m)
        p=[-1]+[0]*(m-1)+[1]
        for d in D[:-1]:
            p,r=quotient(p,cycl[d])
            check(not any(r),'cyclotomic division')
        cycl[m]=p
        U=units(m)
        counts=Counter(((x+y)%m,(pow(x,-1,m)+pow(y,-1,m))%m)
                       for x in U for y in U)
        energy=sum(n*n for n in counts.values())
        check(energy<=2*m*m*len(D)**2,'additive energy')
        check(energy==sum(1 for x in U for y in U for z in U if gcd(x+y-z,m)==1
                          and (x+y)*(z-x)*(z-y)%m==0),'factored coincidence')
        for u in U[:4]:
            for sign in (-1,1):
                total=[0]*m
                main=[0]*m
                for d in D:
                    r=m//d
                    wt=mob(r)*len(units(d))
                    P=[0]*m
                    for x in U:
                        for y in U:
                            if (x*y-sign*u)%d==0:
                                P[(x+y)%m]+=1
                    Q=[0]*m
                    if gcd(d,r)==1:
                        a=pow(r,-1,d)
                        for x in units(d):
                            Q[(r*a*(x+sign*u*pow(x,-1,d)))%m]+=mob(r)**2
                    check(not any(quotient([x-y for x,y in zip(P,Q)],cycl[m])[1]),'CRT lifts')
                    for i in range(m):
                        total[i]+=wt*P[i]
                        if d==m:
                            main[i]+=wt*P[i]
                lost |= any(quotient([x-y for x,y in zip(total,main)],cycl[m])[1])
    check(lost,'lower conductors matter')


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

if __name__ == '__main__':
    verify()
    mutations('verify',[
        ('miss singular sum', '(x+y)*(z-x)*(z-y)%m','(z-x)*(z-y)%m'),
        ('wrong CRT frequency','a=pow(r,-1,d)','a=1'),
        ('retain one sign','x+sign*u*pow(x,-1,d)','x+u*pow(x,-1,d)'),
        ('drop lower conductors','wt=mob(r)*len(units(d))','wt=int(r==1)*len(units(d))')])
    print('PASS CP-W2-120 exact conductor/energy controls')
