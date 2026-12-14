"""CP-W2-133. Exact signed weighted transfer and failure of zero extrapolation."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def verify():
    # Ordinary masses, row densities, nonnegative filter, direct and
    # already-reflected opposite coordinates. Include an empty row.
    rows=[(Q(1,8),Q(3),Q(1,3),[0,0],[0,0]),
          (Q(2,8),Q(2),Q(1,2),[1,3],[-2,1]),
          (Q(3,8),Q(1),Q(3,5),[2,1],[1,-3]),
          (Q(2,8),Q(3),Q(1,4),[2,0],[1,0])]
    for sign,nu in product([-1,1],[[Q(1),Q(0)],[Q(1,2),Q(1,2)]]):
        e=C2=C4=Cw=D=quart=0
        for mass,w,F,u,v in rows:
            energy=sum(h*(a*a+b*b) for h,a,b in zip(nu,u,v))
            corr=2*sum(h*a*b for h,a,b in zip(nu,u,v))
            loss=1-sign*corr/energy if energy else 1
            check(loss*energy==sum(h*(a-sign*b)**2 for h,a,b in zip(nu,u,v)),
                  'weighted loss identity')
            e+=mass*loss
            D+=mass*w*F*u[0]*(u[0]-sign*v[0])
            C2+=mass*w*F*energy
            C4+=mass*w*(F*u[0]*u[0])**2
            Cw+=mass*w*w
            quart+=mass*w*loss**2
        check(quart**2<=8*Cw*e,'density transfer')
        check(D**4*nu[0]**2<=C2*C2*C4*quart,'weighted Holder')
        check(D**8<=8*Cw*(2*C2)**4*C4*C4*e,'ordinary gap')
    values=[]
    for u,v in [(1,1),(3,1),(1,3)]:
        # Equal magnitudes on each row. Density 1, filter 1.
        p=Q(v*v,u*u+v*v)
        signed=p*u*u-(1-p)*v*v
        values.append(2*p-1)
        check(signed==0,'zero weighted cross')
    check(len(set(values))==3 and min(values)<0<max(values),'nonidentification')
    print('gap transfer valid; equal weighted cross, distinct disk means',values)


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
        ('drop sign in loss','1-sign*corr','1-corr'),
        ('normalize zero as energy one','loss*energy==','loss*(energy or 1)=='),
        ('underestimated density','Cw+=mass*w*w','Cw+=mass*w/10'),
        ('uniform instead of matched masses','p=Q(v*v,u*u+v*v)','p=Q(1,2)')])
    print('PASS CP-W2-133 finite controls')
