"""Check the published local PDFs, source ZIPs and page rasters.

Requires pypdf, pypdfium2 and Pillow. Optional --proofs DIR writes
contact sheets for visual inspection. Run after sh paper/build.sh.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile
from pypdf import PdfReader
import pypdfium2
from PIL import Image,ImageChops,ImageOps,ImageDraw
root=Path(__file__).resolve().parents[1]
def need(p,msg):
    if not p: raise ValueError(msg)
def h(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def show(pages,folder,n):
    for offset in range(0,len(pages),12):
        group=pages[offset:offset+12]
        w,h=265,352
        im=Image.new("L",(4*w,((len(group)+3)//4)*h),225)
        for j,x in enumerate(group):
            x.thumbnail((w-3,h-3),Image.Resampling.LANCZOS)
            im.paste(x,((j%4)*w,(j//4)*h))
        im.save(folder/f'{n}-{offset//12+1}.png')
def check(src,folder):
    n=src.stem
    pdf=root/'output'/'pdf'/(n+'.pdf')
    bundle=root/'output'/'arxiv'/(n+'.zip')
    stamp=json.loads((root/'evidence'/'papers'/(n+'.json')).read_text())
    need(stamp['source']==h(src) and stamp['pdf']==h(pdf) and stamp['zip']==h(bundle),n)
    with ZipFile(bundle) as z:
        need(z.namelist()==[src.name] and z.testzip() is None and z.read(src.name)==src.read_bytes(),n)
    file=PdfReader(pdf,strict=True)
    title=file.metadata.title
    heading=re.search(r'\\title(?:\[[^\]]*?\])?\{([^}]+)\}',src.read_text())
    need(heading is not None,n)
    expected=' '.join(heading[1].replace(r'\\',' ').split())
    need(bool(title) and expected==title,(n,expected,title))
    need(file.metadata.author=='Nazeeh Abdul-Hadi',(n,file.metadata.author))
    need(len(file.pages)==stamp['pages'] and not stamp['overfull_boxes'],n)
    links=0
    for page in file.pages:
        for r in page.get('/Annots',[]):
            link=r.get_object()
            need(link.get('/Subtype')=='/Link',str(link))
            action=link.get('/A',{})
            if action.get('/S')=='/URI':
                need(str(action.get('/URI')).startswith(('https://','http://')),(n,action))
            links+=1
    thumbs=[]
    bounds=[]
    with pypdfium2.PdfDocument(str(pdf)) as doc:
        need(len(doc)==stamp['pages'],n)
        for i in range(len(doc)):
            page=doc[i]
            tp=page.get_textpage()
            text=tp.get_text_range() if not hasattr(tp,'get_text_bounded') else tp.get_text_bounded()
            need('??' not in text and len(text.strip())>=16,(n,i+1,text[:180]))
            if i==0:need('abstract' in text.lower(),(n,i+1))
            tp.close()
            bmp=page.render(scale=1.15)
            pic=bmp.to_pil().convert('RGB')
            bmp.close()
            page.close()
            r,g,b=pic.split()
            need(ImageChops.difference(r,g).getbbox() is None
                and ImageChops.difference(g,b).getbbox() is None,(n,i+1,'color'))
            bounds.append(ImageOps.invert(r).getbbox())
            x0,y0,x1,y1=bounds[-1]
            need(x0>36 and y0>24 and x1<pic.width-36 and y1<pic.height-24,(n,i+1,bounds[-1]))
            if folder:
                if i==0:r.save(folder/(n+'-first.png'))
                thumbs.append(r)
    if folder: show(thumbs,folder,n)
    return dict(pages=len(bounds),monochrome=True,links=links,title=title,
                matches_zip=True,pdf=stamp['pdf'],unresolved_markers=0)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--proofs',type=Path)
    args=p.parse_args()
    if args.proofs:args.proofs.mkdir(parents=True,exist_ok=True)
    results={}
    for f in sorted((root/'paper').glob('*.tex')):
        results[f.stem]=check(f,args.proofs)
        print(f.stem,results[f.stem]['pages'],flush=True)
    (root/'evidence'/'papers'/'render.json').write_text(json.dumps(results,indent=2,sort_keys=True)+'\n')
    print('Total pages',sum(v['pages'] for v in results.values()))
if __name__=='__main__':main()
