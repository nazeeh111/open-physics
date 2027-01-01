"""Exercise both span programs, including moving and exceptional directions."""
import argparse
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[1]
solver = runpy.run_path(str(root/'checks'/'span.py'))
checker = runpy.run_path(str(root/'audit'/'span.py'))


def require(x, message):
    if not x:
        raise ArithmeticError(message)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ArithmeticError(('accepted invalid data', str(args)[:95]))


def packed(obj):
    return json.dumps(obj, separators=(',', ':')).encode()


def check_case(tag, obj, d, why, sites=None):
    data = packed(obj)
    cert = solver['certificate'](data)
    require((cert['reason'], cert.get('sites'), cert['dimension']) == (why, sites, d), (tag, cert))
    require((cert['status'] == 'inconclusive') == (why == 'tests_passed'), tag)
    check = checker['verify']
    check(data, packed(cert))
    n = 0
    for key, wrong in [('format', 'cuts-2'), ('input_sha256', '0'*64), ('dimension', d+1),
                       ('dimension', True), ('status', 'unknown'), ('reason', 'fabricated'),
                       ('additional', []), ('sites', [0, 0, 1])]:
        reject(check, data, packed({**cert, key: wrong}))
        n += 1
    reject(check, data+b'\n', packed(cert))
    reject(check, data, b'{"format":"cuts-1",'+packed(cert)[1:])
    print(tag, d, why, sites or '')
    return n+2


def bits(x):
    return format(x, '07b')


def root_checks():
    # These two cuts can also have other obstructions. Test the conic
    # itself to avoid an early return from the all-pairs criterion.
    def check_line(g, h, expected):
        col = {}
        for a, b in [(g, {'1000': 1, '0100': 1}), ({'100': 1, '010': 1}, h)]:
            for u, w in a.items():
                for v, z in b.items():
                    col[u+v] = w*z
        raw = packed({'columns': [col]})
        triple = [0, 1, 2]
        f = solver['point'](solver['read'](raw))
        k = checker['symbolic'](checker['vectors'](raw))
        require(solver['cut'](f, triple) == checker['test'](k, triple) == expected, 'pencil')

    # The first side gives -2*x^2-y^2. On the other side either
    # the same equation or a disjoint pair of roots occurs.
    for c in (-2, 3):
        check_line({'000': 1, '110': -2}, {'0000': 1, '1100': c},
                   'product_lines' if c == -2 else None)
    print('Nonsplit quadratic over the input field and incompatible product directions checked.')


def moving():
    # The triple line is (a,b) tensor 00. The four-site line is
    # (a,b) tensor 000. Neither plane has a shared product generator.
    out = []
    for bit in '01':
        col = {bit+'00'+t: 1 for t in ['0000', '0101', '1010', '1111']}
        col.update({w+bit+'000': 1 for w in ['011', '101', '110']})
        out.append(col)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--large', action='store_true', help='include the complete 128-dimensional span')
    args = parser.parse_args()
    a, b = json.loads((root/'checks'/'example.json').read_bytes())['columns']
    bad = {'110'+t: 1 for t in ['0000', '0101', '1010', '1111']}
    bad['0010000'] = [0, 1]
    # For this pencil the two generators are excluded separately. Mixed
    # directions can lose the product-line property on all 35 cuts.
    u = {**a, **{s: 2 if x == 1 else [0, 2] for s, x in bad.items()}}
    v = {**a, **{s: -1 if x == 1 else [0, -1] for s, x in bad.items()}}
    three = [0, 1, 2]
    yes = 'product_lines'
    no = 'tests_passed'
    pair = 'all_pairs_singular'
    root_checks()
    data = [
        ('both sides move', moving(), 2, yes, three),
        ('moving', [a, b], 2, yes, three),
        ('dependent', [b, a, b], 2, yes, three),
        ('first alone', [a], 1, yes, three),
        ('second alone', [bad], 1, yes, three),
        ('same two together', [a, bad], 2, no, None),
        ('exceptional sample', [u, v], 2, no, None),
        ('single excitations', [{bits(1 << j): 1} for j in range(7)], 7, pair, None),
        ('pair at two leaves', [{bits(i): 1} for i in (0, 64, 3)] +
         [{bits((1 << j)+t): 1} for j in range(2, 6) for t in (0, 64)], 11, pair, None),
        ('one fixed side', [{bits(16*k): 1, bits(16*k+15): 1} for k in range(8)],
         8, 'rank_one', three),
        ('whole coordinate space on a cut',
         [{bits(i): 1} for i in list(range(16))+[16*k for k in range(1, 8)]], 23, yes, three),
        ('large exact coefficient', [{**a, '1110000': [str(10**2200+1), '-4/9']}], 1, yes, three),
    ]
    if args.large:
        data.append(('whole ambient space', [{bits(i): 1} for i in range(128)], 128, no, None))
    n = sum(check_case(tag, {'columns': cols}, d, why, sites) for tag, cols, d, why, sites in data)
    # Change the sites and use exact complex fractions in the dense format.
    order = (3, 0, 4, 1, 5, 6, 2)
    dense = [[0, 0] for _ in range(128)]
    for index, col in enumerate([a, b]):
        for w, value in col.items():
            i = int(''.join(w[t] for t in order), 2)
            dense[i][index] = ['-2/3', '1/5'] if value == 1 else ['-1/5', '-2/3']
    n += check_case('permuted dense span', {'rows': dense}, 2, yes, [1, 3, 6])
    # A forged successful proof, a false negative and a wrong cut.
    for obj, fake in [
        ({'columns': [a, bad]}, dict(status='excluded', reason=yes, sites=three)),
        ({'columns': [a, b]}, dict(sites=[0, 4, 6])),
        ({'columns': [a, b]}, dict(status='inconclusive', reason=no)),
        ({'columns': [a, bad]}, dict(status='excluded', reason=pair)),
    ]:
        x = packed(obj)
        cert = solver['certificate'](x)
        if fake.get('reason') == no:
            cert.pop('sites')
        reject(checker['verify'], x, packed({**cert, **fake}))
        n += 1
    invalid = [b'{}', b'[]', b'{"columns":[{}]}', b'{"columns":[]}', b'{"rows":[[1]]}',
               b'{"columns":[{"0000000":1,"0000000":2}]}', b'{"columns":[{"001":1}]}']
    invalid.extend(packed({'columns': [{'0000000': x}]}) for x in
                   [True, 1.5, None, '3/0', '1.0', [], [1, 2, 3], [0, 0]])
    for obj in invalid:
        reject(solver['read'], obj)
        reject(checker['vectors'], obj)
    print(len(data)+1, 'controls,', n, 'false records rejected,',
          len(invalid), 'bad inputs rejected by both parsers.')


if __name__ == '__main__':
    main()
