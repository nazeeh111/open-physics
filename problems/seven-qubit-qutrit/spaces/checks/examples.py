"""Physical inputs. The first three graph directions are never supplied separately in 'mixed'."""
import argparse
import json
import random

# Bits in an integer are numbered from zero at the right.
ADJ = (2, 49, 88, 100, 102, 90, 60)
OTHER = (56, 20, 10, 5, 3, 1, 0)


def sign(x, label, graph=ADJ):
    edges = sum((x >> i & 1)*(x & row & ((1 << i)-1)).bit_count()
                for i, row in enumerate(graph))
    return (-1)**(edges+(x & label).bit_count())


def mixed(x, extra):
    a, b, c, d, f = (sign(x, j) for j in (0, 14, 64, *extra))
    b += sign(x, 78)
    # The four columns of a real Hadamard mix. The last graph direction is d+(1+i)f.
    return [[a+s*b+t*c+s*t*(d+f), s*t*f] for s in (1, -1) for t in (1, -1)]


def example(name):
    if name in ('short', 'circle'):
        tags, graph = ((0, 71, 88), OTHER) if name == 'short' else ((0, 14, 64), ADJ)
        return {'rows': [[sign(i, j, graph) for j in tags] for i in range(128)]}
    extras = {'mixed': (4, 10), 'bridge': (4, 122), 'eleven': (4, 8), 'larger': (21, 23)}
    if name in extras:
        return {'rows': [mixed(x, extras[name]) for x in range(128)]}
    separate = {'falling': (0, 1, 2, 24), 'empty': (0, 2, 16, 24),
                'residual': (0, 18, 53, 60)}
    if name in separate:
        labels = separate[name]
        return {'rows': [[sign(i, j) for j in labels] for i in range(128)]}
    if name == 'tail':
        return {'columns': [{format(j, '07b'): 1} for j in (0, 1, 2)]}
    if name == 'dense':
        rng = random.Random(368)
        return {'rows': [[[rng.randint(-3, 3), rng.randint(-3, 3)] for _ in range(4)]
                         for _ in range(128)]}
    raise ValueError('unknown example')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('name', choices=('mixed', 'bridge', 'eleven', 'larger', 'falling', 'empty', 'residual', 'short', 'circle', 'tail', 'dense'))
    print(json.dumps(example(p.parse_args().name), separators=(',', ':')))
