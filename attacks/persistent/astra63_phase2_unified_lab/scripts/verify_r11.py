#!/usr/bin/env python3
"""Round 11 exact replay. Run with python3 -B -O scripts/verify_r11.py --self-test.

No external libraries or floating point tolerances. The computations certify
the finite controls only. No script checks the analytic implications.
"""
import argparse
from collections import Counter
from hashlib import sha256
from importlib import import_module
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve()
LAB = HERE.parents[1]
ROOT = LAB.parents[2]
REPORT = LAB / 'ROUND11_REPORT.md'
INBOX = ROOT / 'wiki/inbox/20261213-175206_astra63-phase2-lab_round11_b43f.md'
NAMES = 'group cut scale tilt circle matrix transport completion growth switch packets'.split()
PINS = {'attacks/persistent/astra63_phase2_unified_lab/ROUND10_REPORT.md': '454a9eb5394c45c628a1a6da8ec453d911efd987573def20351f6d5fbc60a8fb',
 'attacks/persistent/astra63_phase2_unified_lab/scripts/verify_r10.py': '07b3e9922d7c724cbdfeea86debcc3cf854c24ae1c27e8eb8df758ee21be9ca9',
 'attacks/wave-15r/statements_only.tar': 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8',
 'statements_only/statements_only/ArtinHolomorphy.lean': '0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84',
 'statements_only/statements_only/DedekindConjecture.lean': '80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4'}
SOURCES = {'circle': '8c1440e54e0da1eba99b52f7db6d9d976b0881a3b502334c862e4281a2f28649',
 'common': '757bcea27a07f5ee3f9e174668522da8f758f1c0b71fbeaeb2d4c1796e4dc19d',
 'completion': 'd51ca2b0f30f8563c4bd294d860aae5ad868f25cfde16b4f734a38b44b0eb3bd',
 'cut': '49f35f742587e9f4c95edea4f02127deb5a25dce7b666518efb565cd74b8b933',
 'group': 'f6d6393f6f7b1a1c42913f0eb23e2c89001e08ea45217f5ddfeda7e8568d5f63',
 'growth': '94fb4c5832b3e1bc1c78b28f189279913d1faac550ceaafaf451112682aea1da',
 'matrix': '9ae5877ada7c931b987d777a7e47cfa23f481c3420e7fa79fac9ea226d1f10a2',
 'packets': '4d50d26bd4d037f4962854f868560fa9231d6a1dda8e4fdb9420afb89268cecf',
 'scale': '37e81dfef50515a40ce1f295fb87dd470628a349c481b3946c31ddb61cd129ef',
 'switch': '77be47882fe6576226869eb43dddfdf303403be1bc84c2e4facad7d3f6d3a351',
 'tilt': '4b34ca3b1e66c5a52a3d2f0e79666256cacdeb97c1db07ec81b1d5a5ee23aa77',
 'transport': '0d1868d94f88c3e2237385327a435c979a394e884b302696f044e7a9cca6a883'}
RECEIPTS = {'circle': '91a23f485584cf6cecba3fd53081982ad8c8c87f07de5c06f37bd2ccfa64e564',
 'completion': '2e73c0b24a99056fc490060e4857a0e35db114008171343ff1d28444a11863ca',
 'cut': '9f98d726fbfc6c3340dc2f65dca75dea4dfb2d899cfb547f706d508ff6a3ebeb',
 'group': '53901348bf1825eac1c8417d5d5980b78d56cbbb170f4e698688033342deb46f',
 'growth': '1027bc412e06b779df0c6cbf7d0836fb7b77cf8a8f77de1375fc90bcbd8ac4b9',
 'matrix': 'a3b1f455f7c2792d44d7ae62947e30da9c7c75c71e13a879eb1ad1371f33da1d',
 'packets': 'a70649897c3aab7321eb3d16405ccec7f18de065b3fcd4006173cf0c0e66a813',
 'scale': '354ad2d8377cb06768ca233bb885d6d4395ca175cd5644d0503579fe1d7fcd88',
 'switch': 'cc0fcb86fb46d715016131f8ee89c169f2e0c0173417beef20ee35c87c9fc47d',
 'tilt': '017775f4591ad67067dab46161e0390f18f4f67d63379a7f52ac7f49df22b9d4',
 'transport': 'e7b46549d894c8ab5569486922a002a7385ea76541cbf05d5c2bfd0c6f23ee3c'}
ZERO = '0'*64
LABELS = ('proved', 'open_assumptions', 'hunches', 'refuted', 'do_not_redo',
          'gate_c_delta', 'research_leverage', 'audit_needed', 'next_attack',
          'deliverables_sha256')
SLOT = re.compile(r'^    (report|verifier|inbox): "([^" \n]+) ([0-9a-f]{64})"$', re.M)


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def digest(raw):
    return sha256(raw).hexdigest()


def checked(raw, expected, name):
    require(digest(raw) == expected, ('sha256', name))


def check_file(path, expected):
    raw = path.read_bytes()
    checked(raw, expected, path)
    return raw


def rejected(test, category, counts):
    try:
        test()
    except (ValueError, TypeError):
        counts[category] += 1
    else:
        raise RuntimeError(('mutation accepted', category))


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), 'duplicate key')
    return obj


def compare(a, b):
    require(type(a) is type(b), 'receipt type')
    if type(b) is dict:
        require(a.keys() == b.keys(), 'receipt fields')
        for k in b:
            compare(a[k], b[k])
    elif type(b) is list:
        require(len(a) == len(b), 'receipt array length')
        for x, y in zip(a, b):
            compare(x, y)
    else:
        require(a == b, 'receipt entry')


def validate(raw, expected, encode):
    compare(json.loads(raw, object_pairs_hook=unique), expected)
    require(raw == encode(expected), 'noncanonical bytes')


def substitutions(node):
    if isinstance(node, dict):
        yield 'extra_key', {**node, '__r11__': 1}
        for k, v in node.items():
            yield 'missing_key', {j: z for j, z in node.items() if j != k}
            for why, new in substitutions(v):
                yield why, {**node, k: new}
    elif isinstance(node, list):
        yield 'extended', node+[0]
        for i, v in enumerate(node):
            yield 'shortened', node[:i]+node[i+1:]
            for why, new in substitutions(v):
                yield why, node[:i]+[new]+node[i+1:]
    else:
        if type(node) is bool:
            yield 'value', not node
            yield 'type', int(node)
        elif type(node) is int:
            yield 'value', -node if node else 1
            yield 'type', bool(node) if node in (0, 1) else str(node)
        else:
            yield 'value', node+'!'
            yield 'type', 0


def receipt_mutations(raw, expected, encode, counts):
    for key, bad in substitutions(expected):
        rejected(lambda: validate(encode(bad), expected, encode), key, counts)
    for key, bad in [('dup', b'{"checks":{},'+raw[1:]), ('space', raw+b' '),
                     ('eof', raw[:-1]), ('repeated', raw+raw)]:
        rejected(lambda: validate(bad, expected, encode), key, counts)
    for i in range(len(raw)):
        bad = raw[:i] + bytes([raw[i] ^ 1]) + raw[i+1:]
        rejected(lambda: checked(bad, digest(raw), 'receipt'), 'low_bit', counts)


def record(raw):
    txt = raw.decode('utf-8')
    require(txt.count('\ncompletion_record:\n') == 1 and txt.endswith('```\n'), 'record frame')
    body = txt.split('\ncompletion_record:\n')[1].removesuffix('```\n')
    require(tuple(re.findall('^  ([a-z_0-9]+):', body, re.M)) == LABELS, 'ten fields')
    tags = SLOT.findall(txt)
    require([t[0] for t in tags] == ['report', 'verifier', 'inbox'], 'three slots')
    require([t[1] for t in tags] == [str(p.relative_to(ROOT)) for p in (REPORT, HERE, INBOX)],
            'slot paths')
    require(tags[1][2] == digest(HERE.read_bytes()), 'verifier seal')
    clear = SLOT.sub(lambda m: m[0] if m[1] == 'verifier' else m[0][:-65]+ZERO+'"', txt)
    return body, tags[0][2], tags[2][2], digest(clear.encode('utf-8'))


def check_docs(a, b, replay):
    x, sa, sb, actual_a = record(a)
    y, ta, tb, actual_b = record(b)
    require(x == y and (sa, sb) == (ta, tb), 'different records')
    require((sa, sb) == (actual_a, actual_b), 'dual-zero seal')
    require(b'replay_r11.txt '+digest(replay).encode() in a, 'replay seal')
    return sa, sb


def doc_mutations(a, b, replay):
    counts = Counter()
    sa, sb = check_docs(a, b, replay)
    def change(x, index, v):
        label = ('report', 'verifier', 'inbox')[index]
        return SLOT.sub(lambda m: m[0] if m[1] != label else m[0][:-65]+v+'"',
                        x.decode()).encode()
    for index in (0, 1, 2):
        for u, v in ((True, False), (False, True), (True, True)):
            aa = change(a, index, ZERO) if u else a
            bb = change(b, index, ZERO) if v else b
            rejected(lambda: check_docs(aa, bb, replay), 'zero', counts)
    for f in (lambda x: change(change(x, 0, sb), 2, sa),
              lambda x: x.replace(b'  proved:', b'  other:', 1),
              lambda x: x.replace(b'    report:', b'    verifier:', 1),
              lambda x: x.replace(b'\ncompletion_record:', b'\ncompletion_record:\ncompletion_record:')):
        rejected(lambda: check_docs(f(a), f(b), replay), 'record', counts)
    for aa, bb, rr in ((b'!'+a, b, replay), (a, b'!'+b, replay), (a, b, replay+b'!')):
        rejected(lambda: check_docs(aa, bb, rr), 'body', counts)
    return sum(counts.values())


def run(self_test, receipts_only):
    require(len(PINS) == 5, 'input inventory')
    for name, sha in PINS.items():
        check_file(ROOT/name, sha)
    require(set(SOURCES) == set(NAMES+['common']) and set(RECEIPTS) == set(NAMES),
            'module inventory')
    for name, sha in SOURCES.items():
        check_file(HERE.parent/(name+'_r11.py'), sha)
    from common_r11 import encode
    lines = ['R11 exact finite replay | inputs 5 | sources 12 | receipts 11']
    counts, computed = Counter(), {}
    total = excluded = 0
    for name in NAMES:
        module = import_module(name+'_r11')
        require(Path(module.__file__).resolve() == HERE.parent/(name+'_r11.py'), 'source path')
        data = module.run(computed['group']) if name == 'cut' else module.run()
        computed[name] = data
        raw = check_file(LAB/(name+'_r11.json'), RECEIPTS[name])
        validate(raw, data, encode)
        n, k = (sum(data[s].values()) for s in ('checks', 'negative_controls'))
        require(n > 0 and k > 0, 'non-vacuity')
        total += n
        excluded += k
        lines.append(f'{name} checks={n} excluded={k} sha256={digest(raw)}')
        if self_test:
            receipt_mutations(raw, data, encode, counts)
    lines.append(f'checks={total} excluded={excluded}')
    if self_test:
        lines.append('receipt mutations '+json.dumps(counts, sort_keys=True, separators=(',', ':')))
        lines.append(f'receipt mutations rejected={sum(counts.values())} accepted=0')
    lines.append('finite controls PASS | no analytic or gate certification')
    out = '\n'.join(lines)+'\n'
    print(out, end='')
    if receipts_only:
        return
    replay = (LAB/'replay_r11.txt').read_bytes()
    if self_test:
        require(replay == out.encode('ascii'), 'transcript')
    a, b = REPORT.read_bytes(), INBOX.read_bytes()
    sa, sb = check_docs(a, b, replay)
    print('report', sa, 'inbox', sb)
    if self_test:
        print('seal mutations rejected='+str(doc_mutations(a, b, replay)), 'accepted=0')
    print('dual-zero seals and replay PASS')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-test', action='store_true', help='exercise mutation controls')
    parser.add_argument('--receipts-only', action='store_true', help='reproduce the finite transcript')
    args = parser.parse_args()
    run(args.self_test, args.receipts_only)
