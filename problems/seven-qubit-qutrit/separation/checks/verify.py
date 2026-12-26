"""Run the independent enumeration, signed elimination and identities."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
AUDIT=HERE.parent/'audit'
DATA=AUDIT/'sets.txt'


def main():
    data=DATA.read_bytes()
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        exe=Path(d)/'count'
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3',
                        str(AUDIT/'count.cpp'),'-o',str(exe)],check=True)
        run=subprocess.run([exe],input=data,stdout=subprocess.PIPE,check=True)
        table=[list(map(int,s.split())) for s in run.stdout.splitlines()]
        if len(table)!=16 or sum(row[2] for row in table)!=27875295:
            raise ArithmeticError('total count')
        print(run.stdout.decode(),end='',flush=True)
        for desc,bad in [('missing representative',data.split(b'\n',1)[1]),
                         ('duplicate orbit',b'0\n0\n')]:
            probe=subprocess.run([exe],input=bad,capture_output=True,cwd=d)
            if probe.returncode!=2 or probe.stderr.strip()!=b'invalid orbit comparison':
                raise ArithmeticError('accepted '+desc)
            print('Rejected',desc,flush=True)
    subprocess.run([sys.executable,'-IB',str(AUDIT/'hamming.py')],check=True)
    subprocess.run([sys.executable,'-IB',str(AUDIT/'check.py')],check=True)
    subprocess.run([sys.executable,'-IB',str(AUDIT/'signed.py'),str(DATA)],check=True)


if __name__=='__main__':
    main()
