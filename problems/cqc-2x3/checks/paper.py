"""Check all proof inputs and optionally replay proofs or compile the exact bundle."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
from contextlib import contextmanager


HERE = Path(__file__).resolve().parent
PAPER = HERE.parent / 'paper'
SOURCE = 'complementary.tex'
ARCHIVE = PAPER / 'arxiv' / 'complementary.tar.gz'
EPOCH = 1796083200  # 2026-12-01 UTC, a fixed build timestamp
TASKS = (
    'excess', 'qutrit', 'obstruction', 'product', 'frame', 'stability', 'event',
    'pressure/littles', 'pressure/knots', 'fair', 'bias', 'questions', 'commuting',
    'plane', 'planes',
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inputs():
    result = {SOURCE: PAPER / SOURCE}
    for line in (HERE / 'proof.sha256').read_text().splitlines():
        value, rel = line.split('  ', 1)
        require(rel.startswith('anc/') and '..' not in Path(rel).parts and
                str(Path(rel)) == rel and rel not in result, 'bad path in proof manifest')
        origin = HERE / rel
        require(origin.is_file() and not origin.is_symlink(), rel)
        require(hashlib.sha256(origin.read_bytes()).hexdigest() == value, rel)
        result[rel] = origin
    actual = {p.relative_to(HERE).as_posix() for p in (HERE / 'anc').rglob('*')
              if p.is_file() and '__pycache__' not in p.parts}
    require(actual == set(result) - {SOURCE}, 'unlisted or missing proof inputs')
    for task in TASKS:
        require('anc/' + task + '.py' in result, task)
    return result


@contextmanager
def bundle(path=ARCHIVE):
    files = inputs()
    with tempfile.TemporaryDirectory(prefix='cqc-') as temp:
        root = Path(temp)
        seen = set()
        with tarfile.open(path, 'r:gz') as archive:
            for member in archive:
                key = member.name
                require(key in files and key not in seen, 'unexpected member ' + key)
                seen.add(key)
                ref = files[key]
                require(member.isreg() and member.size == ref.stat().st_size, key)
                body = archive.extractfile(member).read()
                require(body == ref.read_bytes(), 'bundle mismatch ' + key)
                out = root / key
                out.parent.mkdir(parents=True, exist_ok=True)
                out.write_bytes(body)
        require(seen == set(files), 'missing archive members')
        print('Identical TeX source and', len(files) - 1, 'proof inputs', flush=True)
        yield root


def build(root):
    env = dict(os.environ, SOURCE_DATE_EPOCH=str(EPOCH), FORCE_SOURCE_DATE='1',
               TZ='UTC')
    for _ in range(3):
        ran = subprocess.run(
            ['pdflatex', '-no-shell-escape', '-interaction=nonstopmode',
             '-halt-on-error', '-file-line-error', SOURCE], cwd=root, env=env,
            text=True, encoding='utf-8', errors='replace',
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(ran.returncode == 0, ran.stdout[-3200:])
    log = (root / 'complementary.log').read_text(errors='replace')
    for line in log.splitlines():
        require(not any(s in line for s in ('Overfull', 'LaTeX Warning:',
                'Package hyperref Warning:', 'undefined references',
                'multiply defined', 'Missing character:')), line)
    pdf = root / 'complementary.pdf'
    require(pdf.read_bytes().startswith(b'%PDF-'), 'PDF not generated')
    print(next(l for l in log.splitlines() if l.startswith('Output written')), flush=True)
    return pdf


def run(root, args):
    selected = args.only or TASKS
    accelerator = None
    if args.accelerate and 'planes' in selected:
        accelerator = root / 'schur.so'
        subprocess.run(['cc', '-std=c11', '-Wall', '-Wextra', '-Werror', '-O3',
                        '-fPIC', '-shared', 'schur.c', '-o', str(accelerator)],
                       cwd=root / 'anc', check=True)
    for name in selected:
        command = [sys.executable, '-E', '-s', '-B', '-u', name + '.py']
        if name in ('plane', 'commuting') and args.jobs != 1:
            command += ['--jobs', str(args.jobs)]
        if name == 'planes' and accelerator is not None:
            command += ['--accelerator', str(accelerator)]
        print('Checking', name, flush=True)
        subprocess.run(command, cwd=root / 'anc', check=True)
    print('Completed', len(selected), 'checks', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compile', action='store_true', help='compile the TeX three times')
    parser.add_argument('--replay', action='store_true', help='run all exact checks')
    parser.add_argument('--only', action='append', choices=TASKS, help='run a named check')
    parser.add_argument('--jobs', type=int, default=1, help='workers for plane and commuting')
    parser.add_argument('--accelerate', action='store_true', help='compile the optional C helper')
    args = parser.parse_args()
    require(args.jobs >= 1, 'use a positive job count')
    require(not (args.only and args.replay), 'choose all checks or named checks')
    with bundle() as root:
        if args.compile:
            pdf = build(root)
            if (PAPER / pdf.name).read_bytes() == pdf.read_bytes():
                print('The checked-in PDF is byte-identical.')
            else:
                print('The PDF bytes differ. Check the TeX distribution, fonts and metadata.')
        if args.replay or args.only:
            run(root, args)


if __name__ == '__main__':
    main()
