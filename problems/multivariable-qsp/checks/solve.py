"""Recover the phase classes of all complements of a prescribed top-left entry."""
import argparse
import json
from itertools import product
from pathlib import Path

from algebraic import A
from data import pack, problem, read, write_new
from factor import (ONE, ZERO, absolute, bar, difference, inc, minus, monic,
                    multiply, plus, scaled, shifted)


def degrees(p, m):
    return tuple(max((abs(e[j]) for e in p), default=0) for j in range(m))


def rev(p, d):
    return {minus(d, e): a for e, a in p.items()}


def star(p):
    return {tuple(-k for k in e): a.conjugate() for e, a in p.items()}


def phase(u):
    return u*u.conjugate() == ONE


def parity(p, d):
    return all(all(t % 2 == 0 for t in minus(e, d)) for e in p)


def powers(f, n, m):
    g = {(0,)*m: ONE}
    for _ in range(n):
        g = multiply(g, f)
    return g


def allocations(factors, m):
    """Solve conjugation and reversal equations on prime multiplicities."""
    fs = [g for g, _ in factors]
    es = [k for _, k in factors]
    C = [fs.index(bar(g)) for g in fs]
    R = [fs.index(monic(rev(g, degrees(g, m)))) for g in fs]
    groups, seen, options = [], set(), []
    for i, e in enumerate(es):
        if i in seen:
            continue
        left, right = {i, R[i]}, {C[i], R[C[i]]}
        orbit = left | right
        if any(es[j] != e or C[C[j]] != j or R[R[j]] != j
               or C[R[j]] != R[C[j]] for j in orbit):
            raise ArithmeticError('inconsistent prime orbit')
        seen.update(orbit)
        groups.append((left, right, e))
        if left & right:
            if e % 2:
                return
            options.append([e//2])
        else:
            options.append(range(e+1))
    for choices in product(*options):
        answer = [0]*len(fs)
        for count, (left, right, e) in zip(choices, groups, strict=True):
            for i in left:
                answer[i] = count
            for j in right:
                answer[j] = e-count
        yield answer


def partners(factors, lc, d, raw):
    """Remove the unique monomial and positive-scalar ambiguities."""
    m, z = len(d), (0,)*len(d)
    if not lc.positive():
        return
    box = plus(d, d) if raw else d
    for counts in allocations(factors, m):
        h = {z: lc.sqrt()}
        for (g, _), count in zip(factors, counts, strict=True):
            if count:
                h = multiply(h, powers(g, count, m))
        if rev(h, box) != scaled(h, -1):
            continue
        if raw:
            q = {minus(e, d): a for e, a in h.items()}
            if not parity(q, d):
                continue
        else:
            q = {minus(plus(e, e), d): a for e, a in h.items()}
        yield counts, q


def pair_test(p, q, d):
    """Ito Algorithm 1 at minimal length. Return a word or the failing depth."""
    m, z = len(d), (0,)*len(d)
    suffix = []
    while sum(d):
        if degrees(p, m) != d or degrees(q, m) != d:
            return None, 'degree', len(suffix)
        for j, k in enumerate(d):
            if not k:
                continue
            top = {e: a for e, a in p.items() if e[j] == k}
            cross = {e: a for e, a in q.items() if e[j] == k}
            if not top or top.keys() != cross.keys():
                continue
            first = max(top)
            ratio = top[first]/cross[first]
            if phase(ratio) and top == scaled(cross, ratio):
                break
        else:
            return None, 'face', len(suffix)
        u = ratio.sqrt()
        step = tuple(int(i == j) for i in range(m))
        l, r = {}, {}
        for e in p.keys() | q.keys():
            a = p.get(e, ZERO) * u.conjugate()
            b = q.get(e, ZERO) * u
            inc(l, plus(e, step), (a-b)/2)
            inc(r, plus(e, step), (b-a)/2)
            inc(l, minus(e, step), (a+b)/2)
            inc(r, minus(e, step), (a+b)/2)
        suffix.append((j, u))
        d, p, q = minus(d, step), l, r
    if q or set(p) != {z} or not phase(p[z]):
        return None, 'terminal', len(suffix)
    return (p[z], suffix[::-1]), 'accept', len(suffix)


def witness(base, n, m, p, q):
    """Pad and multiply a completely specified Laurent matrix word independently."""
    from verify import multiply_word
    u0, gates = base
    extra = n-len(gates)
    if extra < 0 or extra % 2:
        raise ArithmeticError('impossible padding')
    i = A(-1).sqrt()
    gates = gates + [(0, i), (0, -i)]*(extra//2)
    order = [j+1 for j, _ in gates]
    phases = [u0] + [u for _, u in gates]
    multiply_word(m, n, p, q, order, phases)
    return {'order': order, 'phases': [u.json() for u in phases]}


def solve(doc, *, raw=False, checkpoint=None):
    """Use at most one checkpoint directory per exact input and mode."""
    from verify import check_checkpoint, verify_class
    m, n, p = problem(doc)
    if checkpoint is not None:
        checkpoint = Path(checkpoint)
        checkpoint.mkdir(parents=True, exist_ok=True)
        info = {'input': doc, 'raw': raw, 'schema': 1}
        header = checkpoint / 'request.json'
        if header.exists():
            saved = read(header)
            if json.dumps(saved, sort_keys=True) != json.dumps(info, sort_keys=True):
                raise ValueError('different request in checkpoint')
        else:
            write_new(header, info)
    z = (0,)*m
    d = degrees(p, m)
    D = sum(d)
    if p != rev(p, z):
        return {'result': 'no', 'reason': 'inversion'}
    if not phase(sum(p.values(), ZERO)):
        return {'result': 'no', 'reason': 'endpoint'}
    if not parity(p, d):
        return {'result': 'no', 'reason': 'parity'}
    if n < D or (n-D) % 2:
        return {'result': 'no', 'reason': 'length'}
    residual = difference({z: ONE}, multiply(p, star(p)))
    if not residual:
        if set(p) != {z}:
            raise ArithmeticError('an inversion-even Laurent unit must be constant')
        return {'result': 'yes', 'reason': 'unit',
                'accepted': [{'Q': [], **witness((p[z], []), n, m, p, {})}]}

    # -a^(2d) R(a), in a or in y=a^2. Keeping the raw option lets us test
    # the larger factorization without assuming that primes survive doubling.
    f = scaled(shifted(residual, plus(d, d)), -1)
    if not raw:
        f = {tuple(k//2 for k in e): a for e, a in f.items()}
    cache = checkpoint / 'factors.json' if checkpoint is not None else None
    if cache is not None and cache.exists():
        cert = read(cache)
        if set(cert) != {'mode', 'leading', 'factors'}:
            raise ValueError('bad checkpoint fields')
        lc, factors = check_checkpoint(doc, cert, raw)
    else:
        lc, factors = absolute(f)
        cert = {'mode': 'raw' if raw else 'squared', 'leading': lc.json(),
                'factors': [[pack(g), e] for g, e in factors]}
        if cache is not None:
            write_new(cache, cert)
    outcomes = {'accepted': [], 'rejected': []}
    for i, (counts, q) in enumerate(partners(factors, lc, d, raw)):
        path = checkpoint / f'class-{i}.json' if checkpoint is not None else None
        if path is not None and path.exists():
            key, record = read(path)
            if record['powers'] != counts or not all(type(k) is int for k in record['powers']):
                raise ValueError('checkpoint classes out of order')
            verify_class(m, n, p, q, d, key, record)
        else:
            if multiply(q, star(q)) != residual:
                raise ArithmeticError('wrong complement norm')
            base, reason, depth = pair_test(p, q, d)
            if base is None:
                key = 'rejected'
                record = {'powers': counts, 'reason': reason, 'peeled': depth}
            else:
                key = 'accepted'
                record = {'powers': counts, 'Q': pack(q), **witness(base, n, m, p, q)}
            if path is not None:
                write_new(path, [key, record])
        outcomes[key].append(record)
    return {'result': 'yes' if outcomes['accepted'] else 'no', 'reason': 'factorization',
            **cert, **outcomes}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input')
    parser.add_argument('output')
    parser.add_argument('--raw', action='store_true', help='factor shifted residual in a')
    parser.add_argument('--checkpoint', type=Path, metavar='DIR',
                        help='save or verify and resume factors and individual phase classes')
    args = parser.parse_args()
    doc = read(args.input)
    if Path(args.output).exists():
        from verify import verify
        answer = read(args.output)
        verify(doc, answer)
        if answer.get('mode') not in (None, 'raw' if args.raw else 'squared'):
            raise ValueError('previous answer uses a different mode')
        print('Reverified existing output.')
    else:
        answer = solve(doc, raw=args.raw, checkpoint=args.checkpoint)
        write_new(args.output, answer)
    print(answer['result'], answer['reason'], len(answer.get('accepted', [])),
          'accepted,', len(answer.get('rejected', [])), 'rejected')


if __name__ == '__main__':
    main()
