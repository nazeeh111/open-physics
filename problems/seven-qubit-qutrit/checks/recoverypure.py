"""Pauli response on the full qutrit. This pair of bounds uses purity."""
import json
from pathlib import Path

from balanced import verify

GOALS=(
    ('bellthreepure', True, (3, -2, 0), 2810),
    ('bellfourpure', True, (-1, 6, 0), 1230),
)

if __name__=='__main__':
    for name,pure,c,bound in GOALS:
        print(name,flush=True)
        verify(json.loads(Path(__file__).with_name(name+'.json').read_text()),pure,c,bound)
