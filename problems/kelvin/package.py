#!/usr/bin/env python3
"""Build the two downloads and the release manifest from the explicit source list."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import os

ROOT=Path(__file__).resolve().parent
LIST=ROOT/'DISTRIBUTION.txt'
HASHES=ROOT/'MANIFEST.sha256'
FULL=ROOT/'output/Kelvin-research.zip'
ATLAS=ROOT/'output/Kelvin-Atlas.zip'
def sources():
    paths=LIST.read_text().splitlines()
    if sorted(set(paths))!=paths:raise ValueError('Unsorted list or repeated name')
    for name in paths:
        path=ROOT/name
        if not path.is_file() or not path.resolve().is_relative_to(ROOT) or path.is_symlink():
            raise ValueError(name)
        if path in (FULL,HASHES,ATLAS) or path.relative_to(ROOT).as_posix()!=name:
            raise ValueError(name)
    if not {'DISTRIBUTION.txt','package.py','verify.py','README.md','run'}<=set(paths):
        raise ValueError('Release files missing')
    return paths

def zip_files(archive,files):
    working=archive.with_suffix('.tmp')
    if working.exists():raise ValueError('Existing temporary output '+str(working))
    archive.parent.mkdir(exist_ok=True,parents=True)
    with ZipFile(working,'x') as z:
        for public,local in files:
            info=ZipInfo(public,date_time=(2026,12,31,0,0,0))
            info.create_system=3
            info.external_attr=(0o100755 if local=='run' else 0o100644)<<16
            z.writestr(info,(ROOT/local).read_bytes(),ZIP_DEFLATED,compresslevel=9)
    with ZipFile(working) as z:
        if z.testzip() is not None or z.namelist()!=[k for k,v in files]:raise ValueError('Archive validation')
        for key,path in files:
            if z.read(key)!=(ROOT/path).read_bytes():raise ValueError(path)
    os.replace(working,archive)
    print(archive.name,archive.stat().st_size,'bytes',len(files),'files',sha256(archive.read_bytes()).hexdigest(),flush=True)

def main():
    names=sources()
    zip_files(ATLAS,[('Kelvin-Atlas.html','visual/Kelvin-Atlas.html')])
    names=sorted(names+[ATLAS.relative_to(ROOT).as_posix()])
    text=''.join(sha256((ROOT/n).read_bytes()).hexdigest()+'  '+n+'\n' for n in names)
    HASHES.write_text(text)
    zip_files(FULL,[('kelvin/'+n,n) for n in sorted(names+[HASHES.name])])
    print('Manifest covers',len(names),'files. It excludes itself and the enclosing ZIP.')
if __name__=='__main__':main()
