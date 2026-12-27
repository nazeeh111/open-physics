"""Build the local proof and check axiom output for every named theorem."""
from pathlib import Path
import re
import subprocess
import argparse

HERE = Path(__file__).resolve().parent
EXPECTED = {'propext', 'Classical.choice', 'Quot.sound'}


def run(*args, source=None):
    result = subprocess.run(args, cwd=HERE, input=source, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode or re.search(r'\b(?:warning|error):', result.stdout):
        raise SystemExit(result.stdout or 'Build failed')
    return result.stdout


def names():
    result = []
    for file in sorted((HERE/'Tradeoffs').glob('*.lean')):
        # A named section must close, but it adds no prefix to declarations.
        scopes = []
        for line in file.read_text().splitlines():
            if line.startswith(('namespace ', 'section ')):
                kind, label = line.split()[:2]
                scopes.append((kind, label))
            if line.startswith('end '):
                if not scopes or scopes.pop()[1] != line.split()[1]:
                    raise SystemExit(f'{file.name}: unmatched {line}')
            m = re.match(r'^(?:@\[[^\]]+\] )?(?:theorem|lemma) ([^ :({]+)', line)
            if m:
                ns = [name for kind, name in scopes if kind == 'namespace']
                result.append('.'.join([*ns, m.group(1)]))
        if scopes:
            raise SystemExit(f'{file.name}: unclosed scopes {scopes}')
    if len(set(result)) != len(result) or 'Tradeoffs.experiment_cost' not in result:
        raise SystemExit('unexpected theorem list')
    return result


def check(out, expected):
    records = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out):
        records[name] = {a.strip() for a in axioms.split(',')}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", out):
        records[name] = set()
    if set(records) != set(expected):
        raise SystemExit('Missing or unexpected reports: ' + repr(set(records) ^ set(expected)))
    for name, observed in records.items():
        if not observed <= EXPECTED:
            raise SystemExit(f'Unexpected axioms for {name}: {observed}')
    print('Audited', len(records), 'reports. Dependency union:', sorted(set().union(*records.values())))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--prebuilt', action='store_true',
                    help='use lean with compiled modules on LEAN_PATH, skipping Lake')
    opts = ap.parse_args()
    print(run('lean', '--version').strip(), flush=True)
    for p in [*sorted((HERE/'Tradeoffs').glob('*.lean')), HERE/'Tradeoffs.lean', HERE/'Acceptance.lean']:
        if re.search(r'\b(?:axiom|admit|sorry|unsafe|native_decide)\b', p.read_text()):
            raise SystemExit('Review forbidden declaration in ' + p.name)
    if not opts.prebuilt:
        print(run('lake', 'build', 'Tradeoffs').strip(), flush=True)
    prefix = [] if opts.prebuilt else ['lake', 'env']
    acceptance = (HERE/'Acceptance.lean').read_text()
    public = re.findall(r'^#print axioms (\S+)', acceptance, re.MULTILINE)
    check(run(*prefix, 'lean', '-DwarningAsError=true', 'Acceptance.lean'), public)
    theorem_names = names()
    # The generated audit needs no scratch file or directory.
    source = 'import Tradeoffs\n' + ''.join('#print axioms '+s+'\n' for s in theorem_names)
    check(run(*prefix, 'lean', '-DwarningAsError=true', '--stdin', source=source),
          theorem_names)
