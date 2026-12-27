"""Run the independent verification from the same data files."""
from pathlib import Path
import subprocess
import sys


def main():
    audit = Path(__file__).resolve().parent.parent / 'audit'
    for script in ('identities.py', 'grid.py', 'fourth.py', 'slots.py'):
        subprocess.run([sys.executable, '-IB', str(audit / script)], check=True)
    print('All independent checks passed.', flush=True)


if __name__ == '__main__':
    main()
