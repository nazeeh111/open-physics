"""Small exact inputs in computational coordinates. No network or stored data."""
import argparse
import json
from pathlib import Path
from runpy import run_path

OLD = run_path(str(Path(__file__).resolve().parents[2] / 'spaces' / 'checks' / 'examples.py'))
EXAMPLES = ('free', 'larger', 'diagonal', 'open', 'sixteen', 'quadratic',
            'circle', 'mixed', 'dense', 'limit', 'unlucky')


def example(name):
    if name == 'diagonal':
        words = (0, 127, 85, 42, 102, 25, 51, 76, 120, 7)
        coefficients = ((1, -1, 2, -2, -2, -2, 1, -2, -1, -2),
                        (-2, 2, 2, -2, -1, -2, 2, -2, -2, -1),
                        (-2, 2, -2, -1, -2, -1, 1, 2, -1, -2))
        return {'columns': [{format(i, '07b'): c for i, c in zip(words, col)}
                            for col in coefficients] + [{'0000001': 1, '0000100': 2, '0010000': 3}]}
    if name == 'limit':
        return {'columns': [{format(i, '07b'): 1} for i in range(11)]}
    if name == 'unlucky':
        # All primitive columns become equal at the chosen prime.
        return {'columns': [{'0000000': 1, format(i, '07b'): 65537} for i in range(1, 5)]}
    if name == 'free':
        G = (0, 0, 24, 36, 68, 72, 48)
        labels = (123, 22, 118, 15, 51, 122)
        weights = (-2, -1, -2, -1, 2, 2)
        mix = dict(zip(labels, weights))
        columns = [{0: 1}, {81: 1}, {102: 1}, mix]
        return {'rows': [[sum(w*OLD['sign'](x, t, G) for t, w in col.items())
                          for col in columns] for x in range(128)]}
    labels = {'open': (0, 5, 71, 73), 'sixteen': (0, 31, 90, 93), 'quadratic': (0, 7, 51, 92)}
    if name in labels:
        return {'rows': [[OLD['sign'](i, j) for j in labels[name]] for i in range(128)]}
    return OLD['example'](name)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('name', choices=EXAMPLES)
    print(json.dumps(example(parser.parse_args().name), separators=(',', ':'), sort_keys=True))
