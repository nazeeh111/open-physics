"""Replay the exact technical source archive in a fresh directory."""
import os
from pathlib import Path
from hashlib import sha256
import subprocess
import zipfile
import tempfile
here=Path(__file__).resolve().parent
out=here/'saari-four.pdf'

env=dict(os.environ,SOURCE_DATE_EPOCH="1798675200",FORCE_SOURCE_DATE="1")
with tempfile.TemporaryDirectory(prefix="four-check-") as folder:
    d=Path(folder)
    with zipfile.ZipFile(here/'saari-four-source.zip') as archive:
        assert archive.testzip() is None
        for k in archive.namelist():
            p=Path(k)
            assert not p.is_absolute() and '..' not in p.parts
            data=archive.read(k)
            if k=='saari-four.tex':
                assert (here/k).read_bytes()==data
            else:
                assert k.startswith('anc/') and (here.parent/k[4:]).read_bytes()==data
        archive.extractall(d)
    for _ in range(3):
        subprocess.run(['pdflatex','-no-shell-escape','-halt-on-error',
                        '-interaction=nonstopmode','-file-line-error',
                        'saari-four.tex'],cwd=d,env=env,stdout=subprocess.DEVNULL,check=True)
    data=(d/out.name).read_bytes()
    log=(d/'saari-four.log').read_text(errors='replace')
    for message in ('LaTeX Warning:', 'Overfull', 'Missing character', 'undefined references','Package amsmath Warning'):
        assert message not in log,message
    print('clean build',len(data),sha256(data).hexdigest(),flush=True)
    assert out.read_bytes()==data
print('PASS all archived inputs and byte-identical clean PDF')
