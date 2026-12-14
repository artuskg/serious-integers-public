"""CP-W2-116. Exact Gram matrix, trace and inertia models over Q."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def gram(rows):
    return [[sum(w*v[i]*v[j] for w,v in rows)
             for j in range(len(rows[0][1]))] for i in range(len(rows[0][1]))]


def charge(M,d):
    n=len(M)
    A=[[F(M[i][j])-d*int(i==j) for j in range(n)] for i in range(n)]
    sig=[0,0]
    for i in range(n):
        p=A[i][i]
        check(p, 'nonzero pivot')
        sig[int(p>0)] += 1
        for j in range(i+1,n):
            for k in range(i+1,n):
                A[j][k] -= A[j][i]*A[i][k]/p
    return sig


def witness(M,signs):
    return sum(F(M[2*i][2*i]+M[2*i+1][2*i+1]+2*s*M[2*i][2*i+1],2)
               for i,s in enumerate(signs))


def verify():
    J=6
    for signs in product([-1,1],repeat=J):
        rows=[]
        for i,s in enumerate(signs):
            for t in (1,-1):
                v=[0]*(2*J)
                v[2*i:2*i+2]=[1,t*s]
                rows.append((t,v))
        for i in range(J-1):
            v=[0]*(2*J)
            v[2*i+1:2*i+3]=[1,1]
            rows.append((F(1,8),v))
        M=gram(rows)
        for direction in (1,-1):
            u=[s*direction for s in signs]
            z=sum(w*sum(F((v[2*i]+t*v[2*i+1])**2,2) for i,t in enumerate(u))
                  for w,v in rows)
            check(z==witness(M,u),'rank-one compression')
            check(direction*z>J,'opposite traces')
            check(charge(M,F(direction,2))==[J,J],'threshold inertia')
        norm=sum(x*x for r in M for x in r)
        check(norm<=9*J,'Frobenius cost')
    # One pair of sites with weight J can mimic the traces but exhausts the norm.
    a,b=[1,1]+[0]*(2*J-2),[1,-1]+[0]*(2*J-2)
    M=gram([(J,a),(-J,b)])
    check(witness(M,[1]*J)==2*J and charge(M,F(1,2))[1]==1,'repeated-site model')
    check(sum(z*z for row in M for z in row)==8*J**2,'concentrated cost')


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
        ('lost modulation', '2*s*M[2*i][2*i+1]', 's*M[2*i][2*i+1]'),
        ('unweighted atoms', 'sum(w*v[i]*v[j]', 'sum(v[i]*v[j]'),
        ('high threshold', 'F(direction,2)', 'F(5*direction,2)'),
        ('unsigned list','rows.append((t,v))','rows.append((1,v))')])
    print('PASS CP-W2-116 local compression models')
