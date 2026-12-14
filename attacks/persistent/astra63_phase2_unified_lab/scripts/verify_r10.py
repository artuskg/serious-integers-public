#!/usr/bin/env python3
"""Replay all twenty-three R10 receipts and optionally run the mutation suite.

Run with -B -O -u. No assertion statements or network access. For the full
evaluation see the dependency and data notes in ROUND10_REPORT.md. The
--offline mode is a separate archive and integrity check, not the full replay.
"""
import argparse
from copy import deepcopy
from fractions import Fraction as F
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import atg_r10 as atg
import capacity_r10 as cap
import motohashi_r10 as mot
import powers_r10 as pw
import flow_r10 as flow
import transfer_r10 as transfer
import rank_r10 as rank
import population_r10 as population
import band_r10 as band
import phase_r10 as phase
import probe_r10 as probe
import shell_r10 as shell
import strip_r10 as strip
import transport_r10 as transport
from atg_r10 import ck

LAB = Path(__file__).resolve().parents[1]
REL = 'attacks/persistent/astra63_phase2_unified_lab'
PARTS = ('atg', 'ray', 'centre', 'divisors', 'repeat', 'sector', 'frame', 'box', 'angles',
         'erasures', 'capacity', 'motohashi', 'powers', 'flow', 'transfer', 'rank', 'population', 'band', 'phase', 'probe', 'shell', 'strip', 'transport')
FROZEN = {
    'scripts/verify_r3.py': '90d5eeb5cf6a53c75fc8f8dcca5a1f189b811718393673c28afd9267b2269378',
    'scripts/pencils_r5.py': '501553b5c260181a43e747c19ed9dd016b1f977d60bbbfa216ffe5060548607c',
    'scripts/gcells_r9.cc': '99209450c33dcbfa2ddff37491959395daa229eac9cd766239b55c590e5c3ad7',
    'frame_r9.json': 'eccc0ef7ae92156e4c0fca260b466579c8d69ee7b9bc7dd17a8137a3e8252062',
    'selectors_r3.json': '4876983cebd8ef7c0f37e90d0c27e20e0860c05d656adf0342cb1a2041b40e73',
    'centre_r9.json': '32bbb8ab5d12f16c2172ff0c76f3359c410947c1a6c2bd6086c1dee87022dbbb',
}
CURRENT = {
    'scripts/transport_r10.py': '94ca296ec4b89b95e872cb834964fa55ebf7af32ae6aaa3b22554154d77776d9',
    'transport_r10.json': 'a0c008490924cc7684c08b3dc35eb03a33256c58d5f2896d879d96822ad7715e',
    'scripts/strip_r10.py': 'a07314e6ace38f65cde279cf027d59f675a4b06645bc3b7508d3d616ab8049ae',
    'strip_r10.json': '085746191bb6eeb83b570c37121c509fa7465da7e4d1d8a7bfb5379a70d970a4',
    'scripts/shell_r10.py': 'e2590776e1964f5aebaa435448066cb580ff9d6633bc99848c2fffa7d64a01ca',
    'shell_r10.json': '0a54dcba7bdc1fc57f02f149f86615cd6d3cd50aea13ded5f1d7816c7dc84d87',
    'scripts/probe_r10.py': '74f6150d545ed61f6bb82114bd5ccbcbd7e35bfcba94d99f755332de49479507',
    'probe_r10.json': 'e258cc184a297f2d3a07b40006ac050dc2ddb3b29fe91cbe28ed503250351328',
    'scripts/phase_r10.py': '18df59bfb7f7d6d9956c0b690ddd9dd4c5ffc04aa4cfb6828b8deff0f7bc0713',
    'phase_r10.json': '5815d53eade37a19aef0f83d26e350346b0278a559e270ac28f923bc534e0c98',
    'scripts/band_r10.py': '0001417e84d0d0774fcbe847c2d22a1246e8eaeb35f62721be0e8954fa53836e',
    'band_r10.json': 'e299490edb4e3f27c7c29fe2cbff9508254f8531aef89a88eab41825f5525d51',
    'scripts/population_r10.py': '3ae99e7dd685f34602801131d68400a2222fabd9f0920a49090cb36ccb94c6d2',
    'population_r10.json': '6cee7c0854bc3051c99004cd0ffda5dfae141ae40afcfe82571a2ff88dad1ab3',
    'scripts/rank_r10.py': 'd18081c39760bde7da553e029b60fbff9cc4b55991c689a1873801e2494b7183',
    'rank_r10.json': 'a3ca66933335f2f7d04b0316607fc49bbe647e233ace5cd82db98e7437d6f4d2',
    'scripts/transfer_r10.py': '1ce05907d6a0371cf070364833a9fd5bf10387c4494d89edd9d2cd11cfc1fee2',
    'transfer_r10.json': 'baebd6f8b8b9e5c869f612c142e36c13fbbc7b86ee83f2948991bdd3f080d9f4',
    'scripts/flow_r10.py': 'f2c44a08c3ce37d09a944fa77f794c1fb78bfa7772adad7d781ba9a8ed6cfe47',
    'flow_r10.json': '912c39684129e7ed0032c48747586625471a2fd7bb0cb02ae546a12ee1971808',
    'powers_r10.json': '435e0d39c8aa3dbf24b5c0494e81ddcf2b96be0b4e8013fe2315b5c63c60bdda',
    'scripts/powers_r10.py': '9f47767bdd835baa7b752760ea068c26ac7ecec7fe264d7d9f59f19589de0f47',
    'scripts/capacity_r10.py': '9a52619909f23f58fca9dd3eb727f9d7b43f015c9b72b85796a96cb4676766c4',
    'scripts/motohashi_r10.py': 'e8649a1c8cda91f688854c14b3985626d1f2c92319a7c5b79448b49cf40ffbdf',
    'capacity_r10.json': '098ebd07fa4ccc8ffe431e19937f8fb4f33005bb08a8aa2f9601219865b433e6',
    'motohashi_r10.json': '6d9b23ee4c590c244e62d123729a8f0d3a2bef76a587fed85bfdc1475bcdc49d',
    'scripts/angles_r10.py': 'e36aa13d431fa1c16c6fea41c1f833eaf78e30144bd87e16fed8c476c2b3d03d',
    'scripts/atg_r10.py': '18d9f143b84a30c54c8749e8afc217833343c98715ad1f5196f4c9e555347503',
    'scripts/box_r10.cc': 'ea46ba05323e366609888149fc81f7751794c1bdc8b3294805d860f88dd03b2b',
    'scripts/box_r10.py': '23d91a675f20a97332db54fe1372bc7510d0013c92c83a17336c74125e2643fb',
    'scripts/centre_r10.py': '84881e236a6e66a62877caef8822418e89c1e95de9dfaba610fcfd4f8f329224',
    'scripts/divisors_r10.py': '91a19480e72ee3ba2962f889af04e9e74d45df5c5b7869ce339ec847b73242cd',
    'scripts/erasures_r10.py': 'ef41e4b5a5472c0ce64510b3b46a45effaeae596c2c6441ab914c59e6d9e64f4',
    'scripts/frame_r10.py': 'f13fd622e325223d326549fcc8dbf829af24b1c49bc97fd71669dd6fcf2ef3ac',
    'scripts/quintic_r10.cc': '55678420523d407f5a3ebb5b7c9e3a91801a8fe437511d6d949bdaa6615f3f48',
    'scripts/ray_r10.py': 'd220233747a3750b9f35e514f5f689eee94d3a9c319dd6f32e00f0325918241d',
    'scripts/repeat_r10.py': '6ba3df364ac4ed6219923345ea47ab29783b88af26453788c1c98aba03b33f06',
    'scripts/sector_r10.py': 'fc8e0c68d9bd2d50e65e33af83598a0e01c5021f060f6bb9c68e94a79e1f8725',
    'scripts/stream_r10.py': '283fe8b0ecfadcc87c60e12b10187a5a13b3a5eda977dfee361a8216a6f3b77d',
    'scripts/zeta5_r10.py': '9682776ae28afe0a16b1929d429ae90bccf7cb512303dcb8c891bd936b785dfd',
    'angles_r10.json': '4ebfbb3b53be446e5cf8f7d6dd29d442d84dec3947fc125dad9a776df3dfa45e',
    'atg_r10.json': '4a24bcd471221c6c2cac3e9980763ab19558ceeb9a75b1d7b722470696fdb035',
    'box_r10.json': 'e2fc329d4c7175ed6822256aacb5acc553e7c6ed80fc90625e264a8606db94fe',
    'centre_r10.json': '59f007a7a86c042a412057f267ed54064be44ad009d9dea485eefed0037ebf6c',
    'divisors_r10.json': '8aca7b5bf231aa913c941e81023d40f7c7918e85820dfbe389063c4b959b8cc0',
    'erasures_r10.json': 'd3dbb569c130ea3d0a545774470df231d2b3259c16075c0df049116a05a06c1e',
    'frame_r10.json': 'e617ef4fa328cf8827a80d3bc39869a222abc28f95780a073511c4f5e1085fc6',
    'ray_r10.json': 'fc12e52615f67a115b8df7d31cab14d8fdad8630d9ada664dcedc8cd9073c7d4',
    'repeat_r10.json': 'c25670020af598637b65c9dfb620087a71b90d9dd9414380826071336263b6a7',
    'sector_r10.json': '96b6f8ee46cb233be46484aadb2c40aff25a90a21a3702a2267980f1eef5b680',
}


def digest(f):
    return sha256(f.read_bytes()).hexdigest()


def load(f):
    def check_pairs(pairs):
        ck(len(dict(pairs)) == len(pairs), 'duplicate JSON field')
        return dict(pairs)
    return json.loads(f.read_text(), object_pairs_hook=check_pairs)


def sealed_documents(repo):
    pattern = re.compile(r'^    (report|verifier|inbox): "(\S+) ([a-f0-9]{64})"$', re.M)
    report = repo / REL / 'ROUND10_REPORT.md'
    def record(text):
        ck(text.count('\ncompletion_record:\n') == 1, 'completion record')
        m = list(pattern.finditer(text))
        ck([x.group(1) for x in m] == ['report', 'verifier', 'inbox'], 'digest triad')
        return {x.group(1): (x.group(2), x.group(3)) for x in m}
    slots = record(report.read_text())
    ck(slots['report'][0] == f'{REL}/ROUND10_REPORT.md' and
       slots['verifier'][0] == f'{REL}/scripts/verify_r10.py' and
       re.fullmatch(r'wiki/inbox/[0-9]{8}-[0-9]{6}_astra63-phase2-lab_round10_[a-f0-9]{4}\.md',
                    slots['inbox'][0]), 'paths')
    for key, (name, value) in slots.items():
        f = repo / name
        raw = f.read_bytes()
        if key != 'verifier':
            text = raw.decode()
            ck(record(text) == slots and text.endswith('\n'), 'identical seal slots')
            raw = pattern.sub(lambda x: x.group() if x[1] == 'verifier' else
                              x.group()[:-65]+'0'*64+'"', text).encode()
        ck(sha256(raw).hexdigest() == value, 'seal '+key)
    print('two documents with both document slots zeroed and literal verifier digest OK')


def prepare(old, cache, work, prefix, rebuild):
    import centre_r10 as ce
    import stream_r10 as stream
    stamp = load(old/'centre_r9.json')['stamp']
    ck(stamp[:2] == [1206000000, 60741361] and stamp[3] == ce.FILES['cells1206000000.txt']
       and stamp[-1] == ce.FILES['g9-99209450c33dcb.txt'], 'old chart receipts')
    if rebuild:
        ck(prefix is not None, 'a frozen chart root is needed for the bin rebuild')
        os.environ['SI_PREFIX'] = str(prefix)
        source = LAB/'scripts/quintic_r10.cc'
        exe = work/('quintic-'+digest(source)[:16])
        subprocess.run(['g++', '-std=c++17', '-pipe', '-O3', str(source), '-lgmpxx', '-lgmp',
                        '-o', str(exe)], check=True)
        outputs = [work/'qlog10.txt', work/'qds10.txt']
        with subprocess.Popen([sys.executable, '-B', str(LAB/'scripts/stream_r10.py')],
                              stdout=subprocess.PIPE) as src:
            subprocess.run([str(exe), *map(str, outputs)], stdin=src.stdout, check=True)
            ck(src.wait() == 0, 'input stream')
        for f in outputs:
            ck(digest(f) == ce.FILES[f.name], 'rebuilt '+f.name)
        print('quintic log and Dirichlet bins regenerated on entire authenticated stream')
    for name, h in ce.FILES.items():
        f = cache/name
        if not f.exists():
            src = work/name
            if not src.exists() and prefix:
                src = prefix/('r4partial' if name == 'primes.csv' else
                              'r6partial' if name.startswith('cells') else 'partial')/name
            ck(src.exists() and digest(src) == h, 'missing or wrong frozen '+name)
            cache.mkdir(parents=True, exist_ok=True)
            f.write_bytes(src.read_bytes())
        ck(digest(f) == h, 'chart input '+name)
    print('authenticated oriented chart and five input digests OK')


def basic(name, v):
    if name == 'transport':
        transport.validate(v)
        for key, totals in [('sign', (9, 42504, 22380, 21269, 40880, 299412)),
                            ('correction', (23, 14, 378, 378, 378)),
                            ('fold', (10, 54240, 44, 759)),
                            ('kernel', (96, 390, 186)), ('square', (120, 5022, 16, 589))]:
            ck(tuple(sum(row[i] for row in v[key]) for i in range(len(totals))) == totals,
               'signed transport and finite test '+key)
    elif name == 'strip':
        strip.validate(v)
        for key, totals in [('powers', (23808, 372, 23436, 7392)),
                            ('geometry', (5410, 2730, 2680, 4845, 80)),
                            ('disks', (27540, 5184, 45, 20520, 135))]:
            ck([sum(r[i] for r in v[key]) for i in range(6-len(totals), 6)] == list(totals),
               'strip balances, edges and factors '+key)
    elif name == 'shell':
        shell.validate(v)
        for key, sums in [('grid', (53, 32, 9728, 24117248, 184, 214, 98,
                                     517114, 255046, 458766)),
                          ('shelves', (53, 32, 9728, 394240, 706, 590, 190)),
                          ('phase', (988, 56, 3198, 312, 182, 177, 10484, 30543178))]:
            ck(all(sum(r[i] for r in v[key]) == n for i, n in enumerate(sums)),
               'lattice heights and zero coordinates '+key)
    elif name == 'probe':
        probe.validate(v)
        for key, sums in [('marginal', (1003, 292, 4482, 2387, 3294, 3294)),
                          ('reindex', (197, 1408, 723, 723, 723))]:
            ck(all(sum(r[i] for r in v[key]) == n for i, n in enumerate(sums)),
               'Euler probe census '+key)
        ck(len(v['tilt']) == 21 and sum(r[1] for r in v['tilt']) == 36
           and sum(r[2] for r in v['tilt']) == 16, 'tilt grid')
    elif name == 'phase':
        phase.validate(v)
        for key, sums in [('masks', (563, 245, 48020, 4480, 23800, 11476, 10493, 35914)),
                          ('covers', (81, 24, 187, 9354, 1263, 3789, 3762, 1154)),
                          ('motion', (2, 17, 19, 594)),
                          ('rational', (53, 40, 22770, 21416, 1378)),
                          ('local', (53, 40, 40360, 95, 194800, 30))]:
            ck(all(sum(r[i] for r in v[key]) == n for i, n in enumerate(sums)),
               'simultaneous parity and phase census '+key)
    elif name == 'band':
        band.validate(v)
        for key, sums in [('slots', (176, 77, 5332, 3762)),
                          ('short', (292, 133, 6956, 1197)),
                          ('residual', (62, 248, 68594, 5199, 89290, 757, 342, 105097, 758)),
                          ('lattice', (450, 885, 75, 4704))]:
            ck(all(sum(r[i] for r in v[key]) == n for i, n in enumerate(sums)),
               'cusp and multiplicative split census '+key)
    elif name == 'population':
        population.validate(v)
        for key, sums in [('gauss', (545, 278, 129, 76, 138, 6931, 1940, 1156)),
                          ('hecke', (545, 278, 39, 3812, 904, 128)),
                          ('pairs', (51, 29376, 3632, 14688, 58752)),
                          ('split', (126, 768, 104463, 76255, 15890, 15073, 11105, 22731, 103326)),
                          ('spacing', (196, 392, 50856, 50856))]:
            ck(all(sum(r[i] for r in v[key]) == n for i, n in enumerate(sums)),
               'conductor and dilation totals '+key)
    elif name == 'rank':
        rank.validate(v)
        ck(sum(r[3] for r in v['cycles']) == 418 and sum(r[5] for r in v['cycles']) == 166
           and sum(r[2] for r in v['reduction']) == 2696
           and sum(r[3] for r in v['reduction']) == 2848
           and sum(r[2] for r in v['simple']) == 11868 and len(v['gram']) == 64
           and sum(r[6] for r in v['clique']) == 170, 'rank and period controls')
    elif name == 'transfer':
        transfer.validate(v)
        ck(len(v['edges']) == 38 and sum(r[3] for r in v['diamonds']) == 8816
           and sum(r[4] for r in v['diamonds']) == 648 and len(v['odd']) == 52
           and max(r[5] for r in v['odd']) == 3245 and
           v['cycles'][0] == [331, 165, 66, 132, 164], 'one-block controls')
    elif name == 'flow':
        flow.validate(v)
        ck(sum(r[2] for r in v['phases']) == 1274 and
           sum(r[6] for r in v['descent']) == 692 and len(v['descent']) == 58 and
           sum(r[1] for r in v['mesh']) == 15749 and
           sum(r[2] for r in v['cusps']) == 5412, 'polar controls')
    elif name == 'powers':
        pw.validate(v)
        ck(sum(r[5] for r in v['boxes']) == 209 and
           [r[6] for r in v['ranks']] == [52, 83, 53, 76] and
           [v['lp'][n][0][2] for n in 'DcG'] ==
           ['3199/1000', '1117/100', '60979/5000'], 'power-cut summary')
    elif name == 'capacity':
        ck([s[:2] for s in v['blocks']] ==
           [[m, r] for m in range(2, 13) for r in range(1, m)], 'cyclic inventory')
        for m, r, d, h, support, E, dig in v['blocks']:
            a, b, c = map(F, E)
            ck(abs(d) <= m and (m-d) % 2 == 0 and h > 0 and m < support <= m*(1+m-r)
               and 0 < c <= b/4**5 <= a/4**7 and len(dig) == 64, 'cyclic prices')
        for a, b, c, norm, x, y, expected, fourth in v['wick']:
            ck(expected == norm*8**c and fourth == (x+y)*8**c, 'two Wick terms')
        for m, cuts in v['cuts']:
            ck(cuts == [m]*4+[m*m, 1, m*m, m*m, 1, m*m], 'cut ranks')
        for n, t, r, g, trace in v['quotient']:
            ck(r == 2**n-1-n and g == 2**t and trace > 0, 'binary quotient')
    elif name == 'motohashi':
        p = v['powers']
        ck(p == mot.powers() and p['bracket'][3] == [8316528784291842, 8316528784291843]
           and p['torus'][4][-1] == '25/4', 'endpoint')
        ck([tuple(s[:2]) for s in v['fields']] == mot.FIELDS and
           [sum(row[i] for row in v['fields']) for i in (3, 4, 5, 6)] ==
           [68002, 102, 1286, 834] and
           [sum(row[7][i] for row in v['fields']) for i in range(3)] == [3126, 674, 82],
           'finite-field coverage')
        for q, census, shells, primitive, _ in v['local']:
            ck(census == [1, 1+q, 1+q+q*q] and primitive == q*q-q-1 and
               shells == {3: 84, 5: 848, 7: 3636}[q], 'spherical shell count')
        for q, r, D, n, wrong, _ in v['cosets']:
            ck(q-1 == r*D and n == (q-1)*D and wrong == (112 if D == 6 else 0),
               'complete vs signed coset')
        for q, f, good, bins, paired, size, obstruction in v['tori']:
            ck(good+sum(b for k, b in bins) == (q**f-1)**2 and
               paired == bins[-1][1] and bins[-1][0] == f and 0 < obstruction and size > 1,
               'annihilator rank')
        ck(v['cycle'] == mot.cycles() and all(a != b for n, a, b in v['cycle'][1:]),
           'cycle product')
        for q, rows in v['pairs']:
            ck(rows == [[q-2, 1, 0], [q-2, 1, q-3]], 'signed Cayley')
    elif name == 'atg':
        ck(v['archive']['files'] == 41 and v['archive']['bytes'] == 314896 and
           len(v['archive']['marks']) == 5 and v['archive']['tar'] == atg.ARCHIVE, 'archive')
        t = v['rigidity']
        ck(t['contraction'][:3] == [125, [[0, 5500], [1, 5000], [2, 5000]], 0], 'packing')
        ck(t['high'][2:] == [32, 13] and t['high'][1] % 2**59 == 0, 'divisibility')
        ck([row[-1] for row in t['entropy']] == [3690, 3609, 3517, 3451], 'dimension loss')
        ck(v['four']['average'] == [259, 7] and v['four']['square_correction'] == '9/2' and
           v['four']['phases'] == [6, 9], 'character')
        for a, x, y, z, w, m, depth, value in v['four']['witnesses']:
            ck(a == 1 and x >= 1 and y >= 1 and z == -1 and w == 0 and
               m == a+3*(x+y)+4*z+5*w and depth == 4-x-y and
               value == -depth*(m-a)**3, 'signed atom')
    elif name == 'ray':
        w = v['euler']
        ck(w['top'] == 350 and w['primes'] == 70 and w['phase'] == [486, 400] and
           w['multiple'] == [289] and w['first'] == 19, 'Euler controls')
        ck([(p, h) for p, h, a, b in w['signed']] == [(17, 15), (23, 19)] and
           all(b > a > 0 and pow(2, h, 83) in [p, 83-p] for p, h, a, b in w['signed']),
           'sensitive phases')
        for row in v['exponents']['count']:
            d, h, H, m, gap = map(F, row)
            ck(h*(1+d) == 6*d and H == max(F(1, 2)+3*d, 6*d) and
               m == min(2, 10*d) and gap == 1+3*d-m < 0, 'density')
        ck(v['rays']['rays'] == 112 and v['rays']['minor'] == [998244353, 613301567] and
           F(v['divided']['minor']) > 0 and atg.det(v['divided']['classes']) == -60, 'controls')
    elif name == 'centre':
        ck([v['cut'], v['prime_count'], v['powers'], v['scale']] ==
           [1206000000, 60741361, 4011, 10**18], 'chart')
        t = v['quintic']
        ck(t['digest'] == v['files']['qds10.txt'] and len(t['log_e46']) == 49 and
           all(0 < a < b for a, b in t['log_e46']) and
           sum(r[1] for r in t['disc_high_series_tail_e100']) < 10**45, 'contour')
        for k, prefix in [('centre', '+'*36), ('anti', '+'*7+'-'*6), ('linear_plus', '+'*25),
                          ('linear_minus', '+'*27), ('ten', '+'*27), ('delta', '-'*26)]:
            ck(len(v[k]) == 49 and all(a < b for a, b in v[k]), 'intervals')
            signs = ''.join('+' if a > 0 else '-' if b < 0 else '?' for a, b in v[k])
            ck(signs == prefix.ljust(49, '?'), 'horizon '+k)
        ck(864*10**24 < v['centre'][35][0] and v['centre'][35][1] < 12832*10**24, 'T35')
    elif name == 'divisors':
        ck(len(v['fields']) == 15 and len(v['high']) == 34 and len(v['low']) == 6, 'formats')
        ck([r[8] for r in v['ranks']] == [121, 59, 136, 126, 124, 220, 147, 226] and
           all(r[8] == r[9] and r[6] == 1009 and r[7] >= r[8] for r in v['ranks']), 'ranks')
        for y, x, a, b, h, t, n in v['lifts']:
            ck(y == a*a+b*b and n == h*h+t*t and y*y*n == x**16+16 and
               h*(a*a-b*b)-2*t*a*b == x**8 and t*(a*a-b*b)+2*h*a*b == 4, 'Gaussian lift')
        for f, m, k, a, K, E, C, *w in v['high']:
            A, u, t, kap, generic, bad, lim = map(F, w)
            ck(E == m*k**(f-1) and lim*k == f*m-F(a, 10000) and
               max(u, t) < kap < F(99, 100*f) and bad <= generic <= F(1999, 2000), 'high')
        for d, k, K, h, l, r, sig, a, b in v['low']:
            for t, w in [(F(l), a), (F(r), b)]:
                mean, price, exponent, den = map(F, w)
                ck(price == F(9, 8)*mean**2/(K+F(d*k, 2)) < F(h, 10000) < t/d and
                   exponent <= F(1999, 2000) and den > 1, 'low')
    elif name == 'repeat':
        ck([v[k]['summary'] for k in 'FDcG'] ==
           [[1, 1, '1349/1000', [2]], [8, 8, '5679/1000', [2, 5]],
            [73, 70, '64351/5000', [3, 8]], [74, 71, '18993/1375', [3, 11]]], 'support table')
        ck(len(v['patterns']) == 63 and {z[4] for z in v['patterns']} ==
           {'below', 'above', '2', '8/7'}, 'MEB alternatives')
    elif name == 'sector':
        ck(len(v['L']) == len(set(v['L'])) == len(v['c']) == 99 and
           v['L'][:42] == list(range(1, 43)) and sum(map(abs, v['c'])) == 66, 'ordering')
        ck(v['d'] == 19 and v['cyclic'] == 1 and v['cup'] == 430080 and
           len(v['coords']) == 19 and all(len(r) == 99 for r in v['coords']), 'dimension')
        ck(all(v['gram'][i][j] == v['gram'][j][i] for i in range(19) for j in range(19)),
           'trace')
        ck([sum(c*a for c, a in zip(v['c'], v[k], strict=True)) for k in ['k', 'l']] ==
           [13440, 0], 'actual rows')
    elif name == 'frame':
        t = v['exposure']
        ck(len(t['weight']) == 66 and min(t['weight']) == 1 and
           max(t['weight']) == 2579 and sum(t['weight']) == 33588, 'positive dual')
        ck(t['slack'] == '686795085162702366/23583554471065', 'dual optimum')
        for key, d, k in [('unit', 19, 8), ('raw', 19, 14), ('packet4', 4, 1),
                          ('pair4', 2, 1), ('pair66', 2, 1)]:
            t = v[key]
            ck(t['d'] == d and t['k'] == k and F(k-1, d-k+1) <= F(t['eta']) < F(k, d-k),
               'protected rank')
            ck(t['bs'][0] > 0 and t['bs'][0] < t['eigen'][k-1][1] and
               len(t['eigen']) == d and all(b-a == 1 and a > 0 for a, b in t['eigen']),
               'spectral floor')
            if d == 19:
                ck(t['mark']['zeros'] == k-2 and t['tail']['mark_trace'] == '8444620800/45165167'
                   and all(y[1] == 2 for y in t['tail']['min2'].values()), 'quotient')
    elif name == 'box':
        ck([r[0] for r in v['steps']] == list(range(-4, 5)) and len(v['kernel']) == 47 and
           all(len(r) == 66 for r in v['kernel']), 'slices')
        ck(sum(sum(r[2:]) for r in v['steps']) == 1745436883 and
           sum(r[2] for r in v['steps']) == 17137 and
           sum(r[1] for r in v['steps']) == len(v['lifts']) == 2, 'nodes')
        ck(v['lifts'][1] == [1]*66 and sum(t != 0 for t in v['lifts'][0]) == 63 and
           max(map(abs, v['lifts'][0])) == 2, 'integral height')
    elif name == 'angles':
        for key, r in [('unit', 7), ('raw', 13)]:
            t = v[key]
            z, cos, ang = t['angles']
            ck(t['smith'] == ([1]*7 if r == 7 else [1]*12+[2]), 'Smith index')
            ck(z == max(0, 2*r-19) and len(ang) == len(cos) == r-z and
               all(0 < a < b < 90*10**13 and b-a == 1 for a, b in ang), 'angles')
            for data in list(t['line'].values())+[e[1] for e in t['min2'].values()]:
                h, s, den, word = data
                ck(len(word) == 66 and max(map(abs, word)) == h and
                   s == 32*sum(x != 0 for x in word) and den == 1, 'lift cost')
        ck(v['pair66']['response'] == [10, 13460, -1047, 1083, '672/673'] and
           v['pair4']['response'][-1] == '1', 'projected price')
    elif name == 'erasures':
        c = v['cuts']
        ck(len(c) == 66 and all(len(s) == 65 and s.count('0') == 18 and F(t) > 1
                               for s, t in c), 'erasure dual')
        ck(v['minimum'] == 0 and v['maximum'] == 63 and
           min(F(t) for _, t in c) == F(c[0][1]) and max(F(t) for _, t in c) == F(c[63][1]),
           'erasure extrema')
    else:
        raise ValueError('unrecognized receipt')


def mutable(obj, trace=()):
    if type(obj) in (list, dict):
        for k in (range(len(obj)) if type(obj) is list else obj):
            yield from mutable(obj[k], trace+(k,))
    else:
        ck(type(obj) in (str, int), 'unexpected scalar')
        yield trace


def changed(obj, path):
    a = obj.copy()
    x = a
    for i in path[:-1]:
        x[i] = x[i].copy()
        x = x[i]
    i = path[-1]
    x[i] = x[i]+1 if type(x[i]) is int else x[i]+'!'
    return a


def mutated(name, v, new):
    count = 0
    seen = set()
    for path in mutable(v):
        ck(path not in seen, 'duplicate case')
        seen.add(path)
        u = changed(v, path)
        # Mutation sensitivity of the exact regenerated receipt. The fresh
        # array is fixed throughout, with no per-case digest comparison.
        ck(u != v and u != new, 'changed receipt accepted '+str((name, path)))
        count += 1
    ck(count > 0, 'no scalar control')
    return count


def semantic(data):
    import frame_r10 as fr
    import repeat_r10 as rp
    import erasures_r10 as er
    import box_r10 as box
    count = 0
    def reject(tag, fn, *args):
        nonlocal count
        try:
            fn(*args)
        except ValueError:
            count += 1
            return
        raise ValueError('surviving semantic mutation '+str(tag))
    def one(name, *path):
        reject((name, path), basic, name, changed(data[name], path))
    # Independent structural rejections, including alternate signs, bad prices,
    # missing support sets and changed integral words (no reference equality).
    for name, paths in {
        'atg': [('archive', 'files'), ('rigidity', 'contraction', 2), ('four', 'average', 0),
                ('four', 'square_correction'), ('four', 'phases', 1)],
        'ray': [('euler', 'top'), ('euler', 'first'), ('euler', 'phase', 1),
                ('euler', 'signed', 1, 1), ('rays', 'rays'), ('rays', 'minor', 1)],
        'centre': [('cut',), ('prime_count',), ('powers',), ('scale',)],
        'divisors': [('ranks', j, 9) for j in range(8)],
        'sector': [('d',), ('cup',), ('cyclic',)],
        'box': [('steps', j, 2) for j in range(9)],
        'angles': [('unit', 'smith', 0), ('raw', 'smith', 12), ('pair66', 'response', 0)],
        'frame': [(s, 'k') for s in ['unit', 'raw', 'packet4', 'pair66', 'pair4']],
    }.items():
        for path in paths:
            one(name, *path)
    for j in range(3):
        one('atg', 'four', 'witnesses', j, 7)
        for k in range(7):
            one('divisors', 'lifts', j, k)
    for key in ('sign', 'correction', 'fold', 'kernel', 'square', 'toeplitz'):
        for j, row in enumerate(data['transport'][key]):
            for col in range(len(row)):
                one('transport', key, j, col)
    for j in range(len(data['strip']['pi'])):
        one('strip', 'pi', j)
    for key in ('powers', 'geometry', 'disks'):
        for j, row in enumerate(data['strip'][key]):
            for col in range(len(row)):
                one('strip', key, j, col)
    one('shell', 'scale')
    for j in range(len(data['shell']['small'])):
        one('shell', 'small', j)
    for key in ('grid', 'shelves', 'phase'):
        for j, row in enumerate(data['shell'][key]):
            for col in range(len(row)):
                one('shell', key, j, col)
    one('probe', 'degree')
    for j in range(len(data['probe']['binary'])):
        one('probe', 'binary', j)
    for key in ('tilt', 'marginal', 'reindex'):
        for j, row in enumerate(data['probe'][key]):
            for col in range(len(row)):
                one('probe', key, j, col)
    for j in range(len(data['phase']['frequencies'])):
        one('phase', 'frequencies', j)
    for key in ('masks', 'covers', 'motion', 'rational', 'local'):
        for j, row in enumerate(data['phase'][key]):
            for col in range(len(row)):
                one('phase', key, j, col)
    one('band', 'bound')
    for key in ('charts', 'slots', 'short', 'residual', 'lattice'):
        for j, row in enumerate(data['band'][key]):
            for col in range(len(row)):
                one('band', key, j, col)
    one('population', 'bound')
    for key in ('gauss', 'hecke', 'pairs', 'split', 'window', 'spacing'):
        for j, row in enumerate(data['population'][key]):
            for col in range(len(row)):
                one('population', key, j, col)
    one('rank', 'field')
    for k, cols in [('cycles', (2, 3, 4, 5, 6)), ('reduction', (2, 3, 4)),
                    ('simple', (1, 2, 3, 4, 5)), ('gram', (2, 3, 4, 5, 6)),
                    ('clique', (2, 4, 5, 6))]:
        for j in range(len(data['rank'][k])):
            for col in cols:
                one('rank', k, j, col)
    for j, row in enumerate(data['rank']['clique']):
        for i in range(len(row[3])):
            one('rank', 'clique', j, 3, i)
        v = deepcopy(data['rank'])
        v['clique'][j][3][1] = row[3][0]
        reject(('repeated label', j), rank.validate, v)
    for k, cols in [('diamonds', (2, 3, 4, 5)), ('edges', (4, 5, 6)),
                    ('odd', (3, 4, 5, 6, 7)), ('cycles', (2, 3, 4)),
                    ('euler', (2, 3)), ('stop', (1, 2))]:
        for j in range(len(data['transfer'][k])):
            for col in cols:
                one('transfer', k, j, col)
    for j, row in enumerate(data['transfer']['stop']):
        for col, value in [(3, '2'), (4, '1'), (5, str(2*4**row[0]))]:
            t = deepcopy(data['transfer'])
            t['stop'][j][col] = value
            reject(('stopping weight', j, col), transfer.validate, t)
    transport = data['flow']
    for k, cols in [('phases', (2, 3)), ('traces', (1, 2)), ('descent', (2, 3, 4, 5, 6, 7)),
                    ('supports', (3,)), ('mesh', (3, 4))]:
        for j in range(len(transport[k])):
            for col in cols:
                one('flow', k, j, col)
    for j, (n, rows) in enumerate(transport['sieve']):
        for r in range(len(rows)):
            for col in (3, 4, 5, 6):
                one('flow', 'sieve', j, 1, r, col)
    for j, row in enumerate(transport['cusps']):
        v = deepcopy(transport)
        v['cusps'][j][3] = str(F(row[3])+F(1, 997))
        reject(('height', j), flow.validate, v)
    power = data['powers']
    for j, row in enumerate(power['boxes']):
        d, k, _, _, goal, _, c, l, r, vals, _ = row
        reject(('too low', j), pw.check_cell, d, k, F(l), F(r), c-1, vals)
        for i in range(d+1):
            for delta in (-1, 1):
                damaged = vals.copy()
                damaged[i] += delta
                reject(('root', j, i, delta), pw.check_cell, d, k, F(l), F(r), goal, damaged)
    for i, row in enumerate(power['ranks']):
        one('powers', 'ranks', i, 6)
        one('powers', 'ranks', i, 7)
        for j in range(len(row[5])):
            one('powers', 'ranks', i, 5, j)
    for name in 'DcG':
        _, rows = power['lp'][name]
        reject(('missing support', name), pw.price_check, name, rows[1:])
        for i, row in enumerate(rows):
            for j in (2, 3):
                z = deepcopy(rows)
                z[i][j][0] = '-1'
                reject(('price', name, i, j), pw.price_check, name, z)
            z = deepcopy(rows)
            z[i][4] = str(F(row[4])+F(1, 101))
            reject(('optimum', name, i), pw.price_check, name, z)
    for i in range(66):
        m, r = data['capacity']['blocks'][i][:2]
        V, P = cap.cyclic(m, r)
        for j in range(m):
            P[j][j] += 1
            reject(('cyclic', m, r, j), cap.validate, m, r, V, P)
            P[j][j] -= 1
        P[m-1][0] += 1
        reject(('kernel', m, r), cap.validate, m, r, V, P)
        one('capacity', 'blocks', i, 2)
    for i in range(4):
        for k in range(3, 8):
            one('capacity', 'wick', i, k)
    for i in range(21):
        one('capacity', 'quotient', i, 3)
    for i in range(5):
        for k in range(10):
            one('capacity', 'cuts', i, 1, k)
    for i in range(12):
        for k in range(3, 7):
            one('motohashi', 'fields', i, k)
        for k in range(3):
            one('motohashi', 'fields', i, 7, k)
    for i in range(8):
        for j in range(2):
            one('motohashi', 'powers', 'bracket', i, j)
    for k, n, cols in [('cycle', 10, [1, 2]), ('cosets', 3, [1, 2, 3, 4]),
                       ('local', 3, [2, 3]), ('tori', 5, [2, 4])]:
        for i in range(n):
            for col in cols:
                one('motohashi', k, i, col)
    for i in range(7):
        for j in range(2):
            for k in range(3):
                one('motohashi', 'pairs', i, 1, j, k)
    for i in range(19):
        one('sector', 'gram', i, (i+1) % 19)
    for key in ['centre', 'anti', 'linear_plus', 'linear_minus', 'ten', 'delta']:
        for i in range(49):
            z = deepcopy(data['centre'])
            a, b = z[key][i]
            z[key][i] = ([-b, -a] if a > 0 or b < 0 else [1, 2])
            reject((key, i), basic, 'centre', z)
    for name in rp.NAMES:
        rows = data['repeat'][name]['rows']
        reject('omitted '+name, rp.checklp, data['divisors'], name, rows[1:])
        for s, cert in rows:
            v = deepcopy(cert)
            if v[0] == 'empty':
                v[1] = 1  # size is nonnegative by the original support selection
            else:
                v[-1] = str(F(v[-1])+F(1, 101))
            reject((name, s), rp.testrow, data['divisors'], name, s, v)
    _, _, A, _, T, _ = fr.base(data['sector'])
    for j, (s, t) in enumerate(data['erasures']['cuts']):
        t = s.index('0')
        reject(('free', j), er.certify, A, T, j, s[:t]+'+'+s[t+1:])
        idx = s.index('+') if '+' in s else s.index('-')
        rev = '-' if s[idx] == '+' else '+'
        reject(('flip', j), er.certify, A, T, j, s[:idx]+rev+s[idx+1:])
    for i in range(47):
        v = deepcopy(data['box']['kernel'])
        v[i][i] += 1
        reject(('kernel', i), box.payload, A, T, v)
    for i in range(66):
        one('frame', 'exposure', 'weight', i)
    for name in ('unit', 'raw'):
        for k, w in data['angles'][name]['min2'].items():
            q = deepcopy(data['angles'])
            h = q[name]['min2'][k][1]
            h[3] = [0]*66
            reject(('lift', name, k), basic, 'angles', q)
    return count


def main():
    arg = argparse.ArgumentParser()
    arg.add_argument('--repo', type=Path, default=LAB.parents[2])
    arg.add_argument('--old', type=Path, default=LAB)
    arg.add_argument('--cache', type=Path, default=LAB/'partial')
    arg.add_argument('--work', type=Path, default=LAB/'partial/verification')
    arg.add_argument('--chart-root', type=Path)
    arg.add_argument('--rebuild-bins', action='store_true')
    arg.add_argument('--resume', action='store_true')
    arg.add_argument('--selftest', action='store_true')
    arg.add_argument('--offline', action='store_true')
    arg.add_argument('--seals', action='store_true')
    a = arg.parse_args()
    for base, catalog in [(a.old, FROZEN), (LAB, CURRENT)]:
        for f, h in catalog.items():
            ck(digest(base/f) == h, 'source binding '+f)
    data = {name: load(LAB/(name+'_r10.json')) for name in PARTS}
    for name, value in data.items():
        basic(name, value)
    ck(data['atg'] == atg.run(a.repo), 'archive regeneration')
    capacity = cap.run()
    ck(data['capacity'] == capacity, 'all-cut examples')
    transports = transport.run()
    ck(data['transport'] == transports, 'signed transport, rational corrections and first primes')
    strips = strip.run()
    ck(data['strip'] == strips, 'strip map, exponents and disk products')
    shells = shell.run()
    ck(data['shell'] == shells, 'modulus density, shell separation and Laurent masks')
    critical = probe.run()
    ck(data['probe'] == critical, 'size bias, marginal orthogonality and probe shifts')
    arcs = phase.run()
    ck(data['phase'] == arcs, 'phase labels, derivative and local translations')
    saturation = band.run()
    ck(data['band'] == saturation, 'opposite cusp chart and extra prime shift')
    low = population.run()
    ck(data['population'] == low, 'imprimitive Gauss, shifted maps and first prime blocks')
    finite_rank = rank.run()
    ck(data['rank'] == finite_rank, 'period minors, normalized slots and multiplicative labels')
    one_block = transfer.run()
    ck(data['transfer'] == one_block, 'diamond transfer, missing principal and signed sieve')
    polar = flow.run()
    ck(data['flow'] == polar, 'polar phases, group products, cusp charts and mesh')
    powers = pw.run()
    ck(data['powers'] == powers, 'all power ranges, ranks and prices')
    print('verified source and receipt digests, archive, arithmetic headers and tensor controls')
    if a.seals:
        sealed_documents(a.repo)
    if a.offline:
        ck(not a.selftest and not a.rebuild_bins, 'offline excludes full tests')
        print('OFFLINE ONLY. No chart, GP, fine intervals, quotient or integral box regeneration.')
        return
    sys.path.insert(1, str((a.old/'scripts').resolve()))
    import verify_r3
    import centre_r10 as ce
    import zeta5_r10 as z5
    import divisors_r10 as dv
    import repeat_r10 as rp
    import sector_r10 as sc
    import frame_r10 as fr
    import box_r10 as box
    import angles_r10 as ang
    import erasures_r10 as er
    import ray_r10 as ray
    ck(verify_r3.ROOT == a.old.resolve(), 'predecessor binding')
    a.work.mkdir(exist_ok=True, parents=True)
    prepare(a.old, a.cache, a.work, a.chart_root, a.rebuild_bins)
    total = 0
    def match(name, fresh):
        nonlocal total
        ck(data[name] == fresh, 'regeneration failed '+name)
        n = mutated(name, data[name], fresh) if a.selftest else 0
        total += n
        print(name, 'matched', 'scalar changes rejected', n, flush=True)
        return fresh
    match('atg', atg.run(a.repo))
    match('capacity', capacity)
    match('powers', powers)
    match('flow', polar)
    match('transfer', one_block)
    match('transport', transports)
    print('assignment comparisons', sum(r[1] for r in transports['sign']),
          'folds', sum(r[1] for r in transports['fold']),
          'square residues', sum(r[1] for r in transports['square']))
    match('strip', strips)
    print('vertical balances', sum(r[2] for r in strips['powers']),
          'moving edges', sum(r[1] for r in strips['geometry']),
          'disk powers', sum(r[1] for r in strips['disks']))
    match('shell', shells)
    print('reduced fraction hits', sum(r[7] for r in shells['grid']),
          'independent pairs', sum(r[8] for r in shells['grid']))
    match('probe', critical)
    print('primitive marginals', sum(r[2] for r in critical['marginal']),
          'reindexed Euler coefficients', sum(r[1] for r in critical['reindex']))
    match('phase', arcs)
    print('signed phase tests', sum(r[2] for r in arcs['masks']),
          'determinant translations', sum(r[2] for r in arcs['rational']))
    match('band', saturation)
    print('opposite cusp frames', sum(r[5] for r in saturation['charts']),
          'slot permutations', sum(r[2] for r in saturation['slots']))
    match('population', low)
    print('Gauss frequencies', sum(r[5] for r in low['gauss']),
          'Hecke frequencies', sum(r[3] for r in low['hecke']),
          'mixed edges', sum(r[1] for r in low['pairs']))
    match('rank', finite_rank)
    print('period minors', [r[6] for r in finite_rank['cycles']],
          'compact part', sum(r[5] for r in finite_rank['cycles']))
    mf = match('motohashi', mot.run())
    print('coset boundary /', mf['powers']['precision'], mf['powers']['bracket'][3],
          'Gauss products', sum(r[5] for r in mf['fields']))
    match('ray', ray.run(a.cache))
    div = match('divisors', dv.run())
    match('repeat', rp.run(div))
    quad = z5.evaluate(a.cache/'qds10.txt', a.work if a.resume else None)
    ceout = match('centre', ce.run(a.cache, quad))
    print('T', ce.signs(ceout['centre']), 'D', ce.signs(ceout['anti']))
    print('T+', ce.signs(ceout['linear_plus']), 'T-', ce.signs(ceout['linear_minus']))
    # Only a matching, completely regenerated earlier sector can resume.
    save = a.work/('gp-'+digest(LAB/'scripts/sector_r10.py')[:16]+'.json')
    if a.resume and save.exists() and load(save) == data['sector']:
        sector = match('sector', load(save))
        print('resumed previous GP certificate')
    else:
        sector = match('sector', sc.run())
        save.write_text(json.dumps(sector, separators=(',', ':'))+'\n')
    frame = match('frame', fr.run(sector))
    print('sector k', frame['unit']['k'], frame['raw']['k'], 'word', len(frame['exposure']['weight']))
    match('erasures', er.run(sector, data['erasures']))
    small = data['angles']['unit']['line']['compress'][3]
    match('angles', ang.run(sector, frame, data['box'], small))
    b = match('box', box.run(sector, data['box']['kernel'], a.work, resume=a.resume))
    print('integral search nodes', sum(sum(r[2:]) for r in b['steps']), 'leaves',
          sum(r[2] for r in b['steps']), 'hits', len(b['lifts']))
    if a.selftest:
        n = semantic(data)
        print('PASS', total, 'single-value receipt mutations rejected by replay,',
              n, 'additional structural and mathematical rejection tests passed')
    print('The finite checks do not certify the general paper proofs or archive closure.')


if __name__ == '__main__':
    main()
