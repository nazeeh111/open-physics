"""Regression for an altered integer seam on the actual 15-cell control."""
from pathlib import Path
import gzip,json,subprocess,sys,tempfile,os

if not __debug__:
    raise RuntimeError('The regression driver requires assertions.')

def regression():
    here=Path(__file__).resolve().parent
    original=gzip.decompress((here/'ST.json.gz').read_bytes())
    doc=json.loads(original)
    doc['faces'][0][-1][0][2][0]+=1
    scratch=here.parents[1]/'.scratch'
    scratch.mkdir(exist_ok=True)
    fd,name=tempfile.mkstemp(suffix='.json.gz',dir=scratch)
    os.close(fd)
    try:
        broken=Path(name)
        broken.write_bytes(gzip.compress(json.dumps(doc).encode(),mtime=0))
        for options in ([],['-O'],['-OO']):
            p=subprocess.run([sys.executable,'-B',*options,'certify.py',name],
                             cwd=here,capture_output=True,text=True)
            required='Verification requires assertions' if options else 'AssertionError'
            assert p.returncode and not p.stdout and required in p.stderr,(p.returncode,p.stdout,p.stderr)
            print('Rejected altered ST rim without issuing a certificate',*(options or ['default']))
    finally:
        Path(name).unlink(missing_ok=True)

if __name__=='__main__':
    regression()
