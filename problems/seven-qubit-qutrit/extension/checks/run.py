"""Reproduce all integer certificates from the unpacked archive."""
from pathlib import Path
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import controls
import cover
import gap


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--recover',action='store_true',
                        help='also solve for the four sets of covering weights from scratch')
    args = parser.parse_args()
    controls.run()
    gap.check_intervals(json.loads((HERE/'gap.json').read_bytes()))
    cover.check_all(args.recover)
    print('Five intervals and four error-span inequalities verified exactly.')


if __name__ == '__main__':
    main()
