"""Check the actual typeset papers and match the extracted sources in each ZIP."""
from pathlib import Path
import pypdf,zipfile,hashlib,re
root=Path(__file__).resolve().parents[1]
papers={
'kelvin':('paper/tex','output/pdf/Collective-stability.pdf',26),
'companion':('paper/appendix','output/pdf/Proof-companion.pdf',73),
'profile':('investigations/profile','investigations/profile/profile.pdf',9),
'alternatives':('investigations/profile','investigations/profile/alternatives.pdf',2)}
def verify(name,folder,path,floor):
    with zipfile.ZipFile(root/'paper/arxiv'/(name+'.zip')) as z:
        assert z.testzip() is None
        assert name+'.tex' in z.namelist()
        for entry in z.namelist():
            assert re.fullmatch('[a-z]+[.]tex',entry)
            assert z.read(entry)==(root/folder/entry).read_bytes(),entry
    src=root/path
    pdf=pypdf.PdfReader(src)
    assert 'pdfTeX' in str(pdf.metadata.producer)
    assert len(pdf.pages)>=floor
    for k,page in enumerate(pdf.pages,1):
        text=page.extract_text()
        assert len(text)>72 and not any(w in text for w in ['??','\ufffd','/Users/']),(path,k,text[:120])
        assert len(page.get_contents().get_data())>160
    print(name,len(pdf.pages),'pages. Sources match. PDF',hashlib.sha256(src.read_bytes()).hexdigest(),flush=True)

if __name__=='__main__':
    if not __debug__:raise ValueError('Assertions required')
    for name,fields in papers.items():verify(name,*fields)
