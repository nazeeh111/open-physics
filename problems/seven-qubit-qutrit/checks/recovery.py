"""Pauli response on the full qutrit. Both upper bounds apply without purity."""
import json
from pathlib import Path

from balanced import verify

GOALS=(
    ('bellthree', False, (3, -2, 0), 3820),
    ('bellfour', False, (-1, 6, 0), 2180),
)

if __name__=='__main__':
    for name,pure,c,bound in GOALS:
        print(name,flush=True)
        verify(json.loads(Path(__file__).with_name(name+'.json').read_text()),pure,c,bound)
