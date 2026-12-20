"""Build the local proof and check axiom output for every named theorem."""
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
EXPECTED = {'propext', 'Classical.choice', 'Quot.sound'}


def run(*args):
    result = subprocess.run(args, cwd=HERE, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode or re.search(r'\b(?:warning|error):', result.stdout):
        raise SystemExit(result.stdout or 'Build failed')
    return result.stdout


def names():
    result = []
    for file in sorted((HERE/'MQSP').glob('*.lean')):
        ns = []
        for line in file.read_text().splitlines():
            if line.startswith('namespace '):
                ns.append(line.split()[1])
            if line.startswith('end '):
                if ns.pop() != line.split()[1]:
                    raise SystemExit('namespace mismatch')
            m = re.match(r'^(?:@\[[^\]]+\] )?(?:theorem|lemma) ([^ :({]+)', line)
            if m:
                result.append('.'.join([*ns, m.group(1)]))
    if len(set(result)) != len(result) or 'MQSP.real_synthesis' not in result:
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
    print(run('lean', '--version').strip(), flush=True)
    print(run('lake', 'build', 'MQSP').strip(), flush=True)
    acceptance = (HERE/'Acceptance.lean').read_text()
    public = re.findall(r'^#print axioms (\S+)', acceptance, re.MULTILINE)
    check(run('lake', 'env', 'lean', '-DwarningAsError=true', 'Acceptance.lean'), public)
    theorem_names = names()
    with tempfile.TemporaryDirectory(dir=HERE/'.lake') as temp:
        source = Path(temp)/'CheckAll.lean'
        source.write_text('import MQSP\n' + ''.join('#print axioms '+s+'\n' for s in theorem_names))
        check(run('lake', 'env', 'lean', '-DwarningAsError=true', str(source)), theorem_names)
