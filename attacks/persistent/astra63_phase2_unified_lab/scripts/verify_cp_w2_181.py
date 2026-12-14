"""Boundary tests for the CP144--146 repair. No use of the residue fingerprint as a fault oracle."""
from hashlib import sha256
from pathlib import Path

PINS = {
    144: '335ebe58972ae211e506a9a8a10f828d13bbda73759a17f78abfd35e97e34400',
    145: '7f61e526b52bdbda9b9735e6887dad875e14d2a7f9ce1d04395b3b25216a5d49',
    146: '0cf54372a9f5c9af09a6a9218be6491ca84c9716440b1a57e41c3cad956050d1',
}


def source(i):
    path=Path(__file__).with_name(f'verify_cp_w2_{i}.py')
    data=path.read_bytes()
    if sha256(data).hexdigest()!=PINS[i]:
        raise ValueError(('source mismatch',i))
    return path,data.decode()


def fault(i,entry,old,new,reason):
    path,src=source(i)
    if old==new or src.count(old)!=1:
        raise RuntimeError(('ambiguous replacement',old))
    env={'__name__':'altered','__file__':str(path)}
    exec(compile(src.replace(old,new),str(path),'exec'),env)
    try:
        env[entry]()
    except AssertionError as err:
        if err.args!=(reason,):
            raise
        print('Rejected',i,reason)
        return
    raise RuntimeError(('escaped',i,old))


def main():
    for i in PINS:
        source(i)
    import verify_cp_w2_144 as bases
    import verify_cp_w2_145 as boxes
    import verify_cp_w2_146 as direct
    bases.validate_parameters()
    bases.underflow()
    boxes.interval_controls()
    direct.focused()
    fault(144,'underflow','-((-hi*hi)>>B)','(hi*hi)>>B','upper square ceiling')
    fault(144,'underflow','-((-h*d)>>B)','(h*d)>>B','mesh argument')
    fault(144,'underflow','return a,b\n\n\ndef kernel',
          'return a,0 if a==0 else b\n\n\ndef kernel','positive subgrid exponential')
    fault(145,'interval_controls','-(-max(vals)//G)','max(vals)//G','product ceiling')
    fault(145,'interval_controls','min(vals)//G','-(-min(vals)//G)','product floor')
    fault(145,'interval_controls','+(850+16/a+2/(N*a*a))/3','+0*(850+16/a+2/(N*a*a))/3',
          'tail plus mesh')
    fault(145,'interval_controls','r=I.q(e).b','r=I.q(e).a','error ceiling')
    # Perturb the formerly unchecked ends separately on the nonprincipal unit 2.
    for sign,lo,hi in ((1,0,2**28),(-1,2**28,0)):
        fault(146,'focused','box=K[sign,0][r]',
              f'box=K[sign,0][r]\n            if sign=={sign} and r==2: box=I(box.a-{lo},box.b+{hi})',
              'noncoprime lift cancellation')
    print('PASS CP-W2-181 interval repair boundaries')


if __name__=='__main__':
    main()
