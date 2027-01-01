"""Failure injection using the real replay driver and launcher in a temporary project."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    (ROOT/'work').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT/'work',prefix='guard-',ignore_cleanup_errors=True) as d:
        trial = Path(d)
        for name in ('src','tests','runs'):
            (trial/name).mkdir()
        for name in ('run','tests/replay.py'):
            shutil.copy2(ROOT/name,trial/name)
        (trial/'runs'/'thermal.json').write_text('{"value": 7}\n')
        script = trial/'src'/'thermal.py'
        log = trial/'work'/'replay'/'logs'/'thermal.json'
        cache = trial/'work'/'replay'/'runs'/'thermal.json'
        command = [sys.executable,'-B','tests/replay.py','--stage','thermal','--bitwise']

        def execute(*args, failure=None):
            run = subprocess.run(command+list(args),cwd=trial,capture_output=True,text=True)
            if (failure is None and run.returncode) or (failure is not None and
                    (not run.returncode or failure not in run.stdout+run.stderr)):
                raise AssertionError((run.returncode, run.stdout[-900:],run.stderr[-900:]))
            return run.stdout

        good = r'''from pathlib import Path
Path('runs/thermal.json').write_text('{"value": 7}\n')
'''
        script.write_text(good)
        execute()
        stamp, prior = log.read_bytes(), cache.read_bytes()
        if 'Already checked' not in execute('--resume'):
            raise AssertionError('valid cache hit missed')
        script.write_text('pass\n')
        for flags in ((),('--resume',)):
            execute(*flags, failure='No fresh regular output')
            if stamp != log.read_bytes() or prior != cache.read_bytes():
                raise AssertionError('empty success changed accepted receipt')
        script.write_text(good.replace('7','9'))
        execute(failure='AssertionError')
        script.write_text(good+'raise SystemExit("failed after writing")\n')
        execute(failure='failed after writing')
        if stamp != log.read_bytes() or prior != cache.read_bytes():
            raise AssertionError('failed calculation replaced a valid result')
        script.write_text(good)
        if 'Already checked' not in execute('--resume'):
            raise AssertionError('cache not recovered after failures')
        cache.write_text('{"value": 1}\n')
        if 'Recomputing' not in execute('--resume') or cache.read_bytes() != prior:
            raise AssertionError('cache corruption was not repaired')
        print('PASS. Empty success, changed input, wrong output, late error, cache hit and corruption.')


if __name__ == '__main__':
    main()
