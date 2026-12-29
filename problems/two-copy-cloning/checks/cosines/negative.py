"""Perturbations of the exact certificate. No working files are changed."""
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent
control = run_path(str(here / 'check.py'))
lines = (here / 'multipliers.txt').read_text(encoding='ascii').splitlines()
blocks, eq, target = control['comparison']()
sizes, ranks, _, _ = control['verify'](lines)
# A negative pivot and a zero pivot with an off-diagonal term must both fail.
num = control['Number']
for bad in ([[num(-1)]], [[num(), num(1)], [num(1), num(2)]]):
    try:
        control['psd'](bad)
    except ArithmeticError:
        continue
    raise ArithmeticError('accepted an indefinite matrix')
# For each PSD block increase a diagonal coefficient. Some diagonal entries
# repeat a symbol but none of the chosen ones vanish as a formal expression.
for j, block in enumerate(blocks):
    i = next(i for i, row in enumerate(block) if any(row[i].values()))
    fields = lines[j].split()
    k = 1 + 3 * (i*(i+1)//2+i)
    fields[k] = str(int(fields[k]) + int(fields[0]))
    changed = lines.copy()
    changed[j] = ' '.join(fields)
    try:
        control['verify'](changed)
    except ArithmeticError as failure:
        if 'identity fails' not in str(failure):
            raise
        continue
    raise ArithmeticError(('accepted a changed coefficient', j))
print('Rejected two indefinite matrices and a positive diagonal change in each of', len(sizes), 'multipliers.')
