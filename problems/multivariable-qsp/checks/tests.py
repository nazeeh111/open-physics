"""Exact integration, negative controls, and agreement with independent sign paths."""
import argparse
from copy import deepcopy
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

from algebraic import A, read_scalar, roots_squarefree
from corners import check as corners_check
from data import pack, read, unpack, write_new
from factor import ONE, ZERO, absolute, multiply
from solve import allocations, pair_test, solve
from verify import prime_check, rejection, verify

HERE = Path(__file__).resolve().parent
I = A(-1).sqrt()
W = (3 + 4*I)/5


def fails(func, *args, **kwargs):
    try:
        func(*args, **kwargs)
    except (ArithmeticError, ValueError, TypeError, KeyError, FileExistsError):
        return
    raise AssertionError('expected rejection in '+func.__name__)


def same_class(q, ref):
    if set(q) != set(ref):
        return False
    if not q:
        return True
    k = min(q)
    phase = q[k]/ref[k]
    return phase*phase.conjugate() == 1 and all(q[e] == ref[e]*phase for e in q)


def direct(m, order, phases):
    """Collect every path in the X eigenbasis. Indices here are zero-based."""
    if not order:
        return {(0,)*m: phases[0]}, {}
    p, q = {}, {}
    for signs in product((-1, 1), repeat=len(order)):
        e = tuple(sum(a for j, a in zip(order, signs) if j == k) for k in range(m))
        x = phases[0]/2
        for i, u in enumerate(phases[1:-1], 1):
            x *= (u+signs[i-1]*signs[i]*u.conjugate())/2
        p[e] = p.get(e, ZERO) + x*phases[-1]
        q[e] = q.get(e, ZERO) + signs[-1]*x*phases[-1].conjugate()
    return tuple({e: a for e, a in z.items() if a} for z in (p, q))


def paths():
    # Includes inverse steps cancelling across a different signal.
    trials = [(2, [], [W]), (2, [1, 1], [W, I, I]), (2, [0, 1, 0], [W, I, 1, I]),
              (3, [0, 1, 2], [W, 1, I, W]), (2, [0, 1, 1, 0], [W, 1, I, 1, I]),
              (2, [1, 0, 1], [I, W, W.conjugate(), 1]),
              (2, [1, 0, 1, 1], [W, W, 1, I, 1]),
              (3, [2, 2, 1, 0, 1], [W, I, W, 1, I, W])]
    for m, order, phases in trials:
        p, q = direct(m, order, list(map(A, phases)))
        doc = {'m': m, 'n': len(order), 'P': pack(p)}
        ans = solve(doc)
        verify(doc, ans)
        assert any(same_class(unpack(row['Q'], m), q) for row in ans['accepted'])
    print('Recovered all', len(trials), 'independent path inputs up to phase.')


def examples(full):
    expects = {
        'zero': ('endpoint', 0), 'unit': ('unit', 1), 'monomial': ('inversion', 0),
        'odd-unit': ('length', 0), 'wrong-length': ('length', 0), 'short': ('length', 0),
        'parity': ('parity', 0), 'phase': ('factorization', 1), 'two': ('factorization', 2),
        'three': ('factorization', 1), 'cube': ('factorization', 2),
        'fixed-prime': ('factorization', 0), 'repeated': ('factorization', 1),
        'sign': ('factorization', 0), 'no-square': ('factorization', 0),
        'absolute': ('factorization', 2), 'nemeth': ('factorization', 0)}
    assert set(expects) == {p.stem for p in (HERE/'examples').glob('*.json')}
    for name, (reason, count) in expects.items():
        doc = read(HERE/'examples'/(name+'.json'))
        cert = HERE/'proofs'/(name+'.json')
        if cert.is_file():
            verify(doc, read(cert))
        ans = solve(doc)
        verify(doc, ans)
        assert ans['reason'] == reason and len(ans.get('accepted', [])) == count
        if name == 'two':
            assert {tuple(w['order']) for w in ans['accepted']} == {(1, 2), (2, 1)}
        if name == 'nemeth':
            assert len(ans['rejected']) == 2 and all(
                (r['reason'], r['peeled']) == ('face', 0) for r in ans['rejected'])
        if name == 'repeated':
            assert all(e == 2 for _, e in ans['factors'])
        if name == 'fixed-prime':
            assert any(e % 2 for _, e in ans['factors'])
        if name in ('two', 'fixed-prime', 'phase') or (full and name in (
                'three', 'cube', 'absolute', 'repeated', 'sign')):
            raw = solve(doc, raw=True)
            verify(doc, raw)
            assert len(raw['accepted']) == count
            for w in raw['accepted']:
                assert any(same_class(unpack(w['Q'], doc['m']), unpack(v['Q'], doc['m']))
                           for v in ans['accepted'])
        print('Checked', name, ans['result'], count)


def delayed_failure():
    """Use a known bad *pair* as a prefix. No claim about other complements."""
    doc, proof = read(HERE/'examples/nemeth.json'), read(HERE/'proofs/nemeth.json')
    verify(doc, read(HERE/'proofs/nemeth-raw.json'))
    p = unpack(doc['P'], 2)
    lead = read_scalar(proof['leading']).sqrt()
    for h, _ in proof['factors']:
        q = {(2*x-2, 2*y-2): a*lead for (x, y), a in unpack(h, 2).items()}
        r = p
        for extra in (1, 2):
            # Right-multiply by a fresh signal, collecting its two powers.
            a, b = {}, {}
            for k in set(r) | set(q):
                for sgn in (-1, 1):
                    c = (r.get(k, ZERO) + sgn*q.get(k, ZERO))/2
                    if c:
                        a[k+(sgn,)], b[k+(sgn,)] = c, sgn*c
            r, q = a, b
            d = (2, 2)+(1,)*extra
            assert pair_test(r, q, d) == (None, 'face', extra)
            assert rejection(r, q, d) == ('face', extra)
    print('Verified raw residual and delayed failures after one and two steps.')


def arithmetic():
    assert A(-1).sqrt()**2 == -1 and I.conjugate() == -I
    for x in [A(0), A('13/37'), W, A(2).sqrt(), A(2**130+17), A(-(2**130+17))]:
        assert read_scalar(x.json()) == x
    for f in [[-2, 0, 0, 1], [1, A(2).sqrt(), I]]:
        roots = roots_squarefree(f)
        assert len(roots) == len(f)-1
        assert all(read_scalar(a.json()) == a for a in roots)
    fails(roots_squarefree, [1, -2, 1])
    fails(read_scalar, {'poly': [-1, 0, 1], 'index': -1})
    fails(read_scalar, 0.125)
    fails(read_scalar, {'mul': '123'})
    read_scalar({'poly': [1, 0, 25], 'index': 0})
    for bad in (1.0, True):
        fails(read_scalar, {'poly': [bad, 0, 25], 'index': 1})
    for malformed in (True, 1.0):
        v = [[[1, 0], {'poly': [-1, 1], 'index': 0}],
             [[-1, 0], {'poly': [-1, malformed], 'index': 0}]]
        for order in (v, v[::-1]):
            fails(solve, {'P': order, 'm': 2, 'n': 1})
    for bad in ({}, '', None, [[[1], 0]], [1]):
        fails(solve, {'P': bad, 'm': 2, 'n': 0})
    fails(unpack, [[[0, 0], 1], [[0, 0], 3]], 2)
    fails(unpack, [[[0.0, 1], 1]], 2)
    fails(solve, {'P': [], 'm': 1, 'n': 0})
    fails(solve, {'P': [], 'm': 2, 'n': -1})
    # Terminal and mismatched-degree diagnostics for out-of-class pair inputs.
    assert pair_test({(0, 0): ONE}, {(0, 0): ONE}, (0, 0))[1] == 'terminal'
    assert pair_test({(1, 0): ONE}, {}, (1, 0))[1] == 'degree'
    f = {(1, 0): ONE, (0, 1): I}
    g = {(1, 0): ONE, (0, 1): -I}
    both = multiply(f, g)
    lc, fs = absolute(multiply(both, both))
    assert lc == 1 and len(fs) == 2 and all(e == 2 for _, e in fs)
    assert list(allocations(fs, 2)) == [[1, 1]]  # reversal swaps conjugates
    assert list(allocations([(f, 1), (g, 1)], 2)) == []
    r = {(1, 1): ONE, (0, 0): -ONE, (1, 0): I, (0, 1): -I}
    rb = {e: c.conjugate() for e, c in r.items()}
    assert list(allocations([(r, 3), (rb, 3)], 2)) == [[0, 3], [1, 2], [2, 1], [3, 0]]
    prime_check(r)
    fails(prime_check, both)
    fails(prime_check, multiply(r, r))
    tri = {(2, 0, 0): ONE, (0, 2, 0): ONE, (0, 0, 2): ONE}
    prime_check(tri)
    assert absolute(tri) == (ONE, [(tri, 1)])
    print('Arithmetic, multiplicity, rank and malformed-input checks passed.')


def damage():
    doc = read(HERE/'examples/two.json')
    ans = solve(doc)
    for idx in (1, 2):
        damaged = deepcopy(ans)
        damaged['accepted'][0]['Q'][idx][1]['poly'][0] = 4.0
        fails(verify, doc, damaged)
    for path, value in [
        (['result'], 'no'), (['accepted', 0, 'order'], [2, 1]),
        (['accepted', 0, 'phases', 0], '-1'), (['accepted', 0, 'phases', 0], 0),
        (['accepted', 0, 'Q', 0, 1], 9), (['accepted', 0, 'order'], [0, 2]),
        (['factors', 0, 1], 2), (['leading'], '1/2'), (['accepted'], ans['accepted'][1:]),
        (['accepted', 0, 'powers'], ans['accepted'][1]['powers'])]:
        d = deepcopy(ans)
        target = d
        for k in path[:-1]:
            target = target[k]
        target[path[-1]] = value
        fails(verify, doc, d)
    with TemporaryDirectory() as folder:
        path = Path(folder)
        invalid = path/'bad.json'
        for text in ('{"n":2,"n":3}', '[1.0]', 'NaN'):
            invalid.write_text(text)
            fails(read, invalid)
        invalid.unlink()
        a = solve(doc, checkpoint=path)
        assert a == solve(doc, checkpoint=path)
        fails(solve, {**doc, 'n': 4}, checkpoint=path)
        fails(solve, doc, checkpoint=path, raw=True)
        header = path/'request.json'
        genuine = read(header)
        for changed in ({**genuine, 'raw': 0}, {**genuine, 'input': {**doc, 'n': 2.0}}):
            header.unlink()
            write_new(header, changed)
            fails(solve, doc, checkpoint=path)
        header.unlink()
        write_new(header, genuine)
        one = path/'class-1.json'
        one.unlink()  # simulate interruption after the first completed class
        assert a == solve(doc, checkpoint=path)
        fails(write_new, one, {})
        altered = read(one)
        original = deepcopy(altered)
        altered[1]['Q'][2][1]['poly'][0] = 4.0
        one.unlink()
        write_new(one, altered)
        fails(solve, doc, checkpoint=path)
        altered = original
        altered[1]['phases'][0] = '0'
        one.unlink()
        write_new(one, altered)
        fails(solve, doc, checkpoint=path)
    print('Tampering, interrupted search and checked resume passed.')


def sharp(d):
    doc = {'m': 2, 'n': d, 'P': [[[2*k-d, 0], f'{comb(d,k)}/{2**d}'] for k in range(d+1)]}
    a = solve(doc)
    verify(doc, a)
    assert len(a['accepted']) == 2**(d//2)
    print('Odd cosine power', d, 'has', len(a['accepted']), 'verified classes.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='compare more raw factorizations and D=5')
    parser.add_argument('--seven', action='store_true', help='also run the slow D=7 stress case')
    opts = parser.parse_args()
    arithmetic()
    damage()
    paths()
    corners_check()
    delayed_failure()
    examples(opts.full)
    if opts.full:
        sharp(5)
    if opts.seven:
        sharp(7)
    print('All checks passed.')
