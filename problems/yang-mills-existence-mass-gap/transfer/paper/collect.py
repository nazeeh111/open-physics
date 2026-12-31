"""Collect the PDFs and the individual submission sources after rendering."""
from __future__ import annotations
import hashlib
from io import BytesIO
import json
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

root=Path(__file__).resolve().parents[1]
def digest(data):
    return hashlib.sha256(data).hexdigest()

def archive(entries,output):
    body=BytesIO()
    with ZipFile(body,'w') as z:
        for name,data in sorted(entries.items()):
            entry=ZipInfo(name,(2026,12,31,0,0,0))
            entry.external_attr=0o100644 << 16
            entry.create_system=3
            z.writestr(entry,data,compress_type=ZIP_DEFLATED,compresslevel=9)
    packed=body.getvalue()
    with ZipFile(BytesIO(packed),'r') as z:
        if z.testzip() or z.namelist()!=sorted(entries):
            raise ValueError('Archive member mismatch')
        for name,data in entries.items():
            if z.read(name)!=data: raise ValueError(name)
    tmp=output.with_name(output.name+'.pending')
    tmp.write_bytes(packed)
    if tmp.read_bytes()!=packed: raise ValueError(output.name)
    tmp.replace(output)
    print(output.name,len(entries),'files',len(packed),'bytes',digest(packed))

def main():
    proof=root/'evidence'/'papers'
    render=json.loads((proof/'render.json').read_text())
    if set(render)!={p.stem for p in (root/'paper').glob('*.tex')}:
        raise ValueError('Re-run paper/check.py')
    entries={}
    for stem,pages in render.items():
        stamp=json.loads((proof/(stem+'.json')).read_text())
        if not pages['monochrome'] or pages['pdf']!=stamp['pdf']:
            raise ValueError(stem)
        if digest((root/'paper'/(stem+'.tex')).read_bytes())!=stamp['source']:
            raise ValueError(stem)
        for kind,dirname,ext in [('pdf','pdf','.pdf'),('zip','arxiv','.zip')]:
            name=dirname+'/'+stem+ext
            data=(root/'output'/name).read_bytes()
            if digest(data)!=stamp[kind]: raise ValueError(name)
            entries[name]=data
    archive(entries,root/'output'/'yang-mills-preprints.zip')

if __name__=='__main__':main()
