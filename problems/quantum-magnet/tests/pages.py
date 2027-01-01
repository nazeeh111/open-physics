"""Visual QA. Run after python3 -B paper/build.py. Writes only to work/."""
from pathlib import Path
import argparse, json, site, sys
sys.path.extend(site.getsitepackages([sys.base_prefix]))
import pypdfium2 as pdf
from pypdf import PdfReader
from PIL import Image,ImageChops,ImageDraw
ROOT=Path(__file__).resolve().parents[1]
def audit(source,out):
    doc=pdf.PdfDocument(str(source))
    reader=PdfReader(source)
    assert len(doc)==len(reader.pages)
    readback=[];pages=[];fonts=set();links=0;inks=[]
    for i,p in enumerate(doc):
        sheet=p.render(scale=1.5).to_pil().convert('RGB')
        r,g,b=sheet.split()
        assert not ImageChops.difference(r,b).getbbox() and not ImageChops.difference(r,g).getbbox()
        bounds=ImageChops.invert(r).getbbox()
        assert bounds and bounds[0]>=64 and bounds[2]<=sheet.width-64 and bounds[1]>=52 and bounds[3]<=sheet.height-42,(i,bounds)
        mask=r.point(lambda x: 255 if x<235 else 0)
        inks.append(round(mask.histogram()[255]/(mask.width*mask.height),4))
        r.save(out/(source.stem+'-p%02d.png'%(i+1)))
        r.thumbnail((288,372));pages.append(r)
        page=reader.pages[i]
        contents=page.extract_text()
        assert '??' not in contents and len(contents)>60,(source,i)
        readback.append(contents)
        for ref in page['/Resources']['/Font'].values():
            f=ref.get_object()
            assert f['/Subtype']!='/Type3'
            desc=f['/FontDescriptor']
            assert any(k in desc for k in ['/FontFile','/FontFile2','/FontFile3'])
            fonts.add(str(f['/BaseFont']).split('+')[-1])
        for obj in page.get('/Annots',[]):
            a=obj.get_object()
            if a.get('/Subtype')=='/Link':
                links+=1
                action=a.get('/A')
                if action and action['/S']=='/GoTo':
                    dest=action['/D']
                    assert isinstance(dest,str) and dest in reader.named_destinations,(source,i,dest)
        p.close()
    doc.close()
    for offset in range(0,len(pages),9):
        sheet=Image.new('L',(3*304,3*400),215)
        pen=ImageDraw.Draw(sheet)
        for k,a in enumerate(pages[offset:offset+9]):
            x=(k%3)*304+8;y=(k//3)*400+8
            sheet.paste(a,(x,y));pen.text((x,y+374),str(offset+k+1),fill=0)
        sheet.save(out/(source.stem+'-%d.png'%(offset//9+1)))
    (out/(source.stem+'.txt')).write_text('\n\f\n'.join(readback))
    print(source.name,len(pages),'monochrome pages,',len(fonts),'embedded fonts,',links,'links, least inked pages',
          [(i+1,x) for i,x in enumerate(inks) if x<.018],flush=True)
    return {'pages':len(pages),'fonts':sorted(fonts),'links':links,'ink_fractions':inks}
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',default='paper')
    args=parser.parse_args()
    target=ROOT/'work'/'pages';target.mkdir(parents=True,exist_ok=True)
    data={n:audit(ROOT/args.source/(n+'.pdf'),target) for n in ('screening','domains','cooling','criterion','equilibrium','hierarchy','patterns','persistence','sideinfo')}
    (target/'audit.json').write_text(json.dumps(data,indent=2)+'\n')
