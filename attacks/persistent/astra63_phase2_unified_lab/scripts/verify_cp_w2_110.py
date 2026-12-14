"""CP-W2-110. Finite controls for centered products and their pairing graphs."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def components(edges,n):
    color = list(range(n))
    for a,b in edges:
        i,j=color[a],color[b]
        color = [i if c==j else c for c in color]
    return sorted(Counter(color).values())


def graphs(h,k,r):
    v = list(range(2*r))
    pos = [i for i in v for _ in range(h if i<r else k)]
    neg = [i for i in v for _ in range(k if i<r else h)]
    d=h+k
    counts=Counter()
    for perm in permutations(range(len(neg))):
        edges = [(x,neg[t]) for x,t in zip(pos,perm)]
        sizes = components(edges,len(v))
        if min(sizes)==1:
            continue
        c=len(sizes)
        counts[c]+=1
        check(sum(s-1 for s in sizes) == 2*r-c >= r,'forest charge')
        check(sum(d*s//2 for s in sizes)==r*d and all(d*s%2==0 for s in sizes),'edge census')
    return counts


def energy(h,k,r,primes,m):
    # One time point, unit coefficients. The all-character comparison is by
    # residues. Exact independent phases are by prime multiplicities.
    allp = Counter()
    exact = Counter()
    for pos in product(primes,repeat=h):
        for neg in product(primes,repeat=k):
            if Counter(pos)==Counter(neg):
                continue
            v=tuple(pos.count(p)-neg.count(p) for p in primes)
            exact[v]+=1
            x=1
            for p,b in zip(primes,v):
                x=x*pow(p,b,m)%m
            allp[x]+=1

    def power(c,op,identity):
        d=Counter({identity:1})
        for _ in range(r):
            e=Counter()
            for x,a in c.items():
                for y,b in d.items():
                    e[op(x,y)] += a*b
            d=e
        return sum(n*n for n in d.values())
    return (power(exact,lambda x,y:tuple(a+b for a,b in zip(x,y)),(0,)*len(primes)),
            power(allp,lambda x,y:x*y%m,1))


def verify():
    check(energy(1,1,3,(2,),131)==(0,0),'one-prime centered square')
    check(graphs(1,1,2)=={1:6,2:3},'derangements of four vertices')
    check(graphs(1,0,3)=={3:6},'matching of singletons')
    p=(2,3,5)
    strict=False
    for h,k,r in [(1,1,2),(2,0,2),(2,2,2),(2,1,2),(1,1,3)]:
        n=(h+k)*r
        m=5**n+6
        a,b=energy(h,k,r,p,m)
        check(a==b>0,'all characters at short length')
        # Removing the centered diagonal can only leave assignments
        # whose pairing graph has no singleton component.
        c=sum(graphs(h,k,r).values())*len(p)**n
        check(c>=a,'pairing domination')
        strict |= c>a
    check(strict,'repeated primes may be overcounted')
    a,b=energy(1,1,2,p,7)
    check(a<b,'long products collide')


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
    mutations('verify', [
        ('leave isolated rows', 'if min(sizes)==1:', 'if min(sizes)==0:'),
        ('remove loop endpoints as components', 'for a,b in edges:', 'for a,b in []:'),
        ('use too small a modulus', 'm=5**n+6', 'm=7'),
        ('omit centering', 'if Counter(pos)==Counter(neg):','if False:')])
    print('PASS CP-W2-110 exact pairing models')
