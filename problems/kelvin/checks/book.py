"""Check the actual typeset papers and match the extracted sources in each ZIP."""
from pathlib import Path
import pypdf,zipfile,hashlib,re,sys
root=Path(__file__).resolve().parents[1]
papers={
'kelvin':('paper/tex','output/pdf/Collective-stability.pdf',26),
'companion':('paper/appendix','output/pdf/Proof-companion.pdf',73),
'chords':('investigations/correlations','investigations/correlations/chords.pdf',15),
'saturation':('investigations/profile','investigations/profile/saturation.pdf',8),
'rounding':('investigations/profile','investigations/profile/rounding.pdf',5),
'uniform':('investigations/profile','investigations/profile/uniform.pdf',6),
'periodic':('investigations/profile','investigations/profile/periodic.pdf',4),
'minimizers':('investigations/correlations/optimized','investigations/correlations/optimized/minimizers.pdf',10),
'endpoint':('investigations/correlations/optimized','investigations/correlations/optimized/endpoint.pdf',9),
'sampling':('investigations/sampling','investigations/sampling/sampling.pdf',10),
'tensor':('investigations/stronger','investigations/stronger/tensor.pdf',7),
'paired':('investigations/stronger','investigations/stronger/paired.pdf',8),
'refinement':('investigations/refinement','investigations/refinement/refinement.pdf',6),
'robin':('investigations/robin','investigations/robin/robin.pdf',6),
'joint':('investigations/stronger','investigations/stronger/joint.pdf',3),
'prices':('investigations/stronger','investigations/stronger/prices.pdf',5),
'tubes':('investigations/tubes','investigations/tubes/tubes.pdf',9),
'sparse':('investigations/sparse','investigations/sparse/sparse.pdf',12),
'barrels':('investigations/adjacency','investigations/adjacency/barrels.pdf',6),
'contacts':('investigations/adjacency','investigations/adjacency/contacts.pdf',6),
'gap':('investigations/gap','investigations/gap/gap.pdf',4),
'rate':('investigations/gap','investigations/gap/rate.pdf',4),
'model':('investigations/gap','investigations/gap/model.pdf',4),
'interior':('investigations/interior','investigations/interior/interior.pdf',4),
'cubic':('investigations/cubic','investigations/cubic/cubic.pdf',7),
'curvature':('investigations/interior','investigations/interior/curvature.pdf',6),
'areas':('investigations/interior','investigations/interior/areas.pdf',4),
'graphdual':('investigations/graphdual','investigations/graphdual/graphdual.pdf',8),
'excision':('investigations/geogap','investigations/geogap/excision.pdf',8),
'gaussian':('investigations/gaussian','investigations/gaussian/gaussian.pdf',5),
'offsets':('investigations/offsets','investigations/offsets/offsets.pdf',5),
'wheels':('investigations/alternates','investigations/alternates/wheels.pdf',8),
'outside':('investigations/gaussian','investigations/gaussian/outside.pdf',2),
'gauge':('investigations/interior','investigations/interior/gauge.pdf',4),
'residual':('investigations/offsets','investigations/offsets/residual.pdf',2),
'terminal':('investigations/interior','investigations/interior/terminal.pdf',4),
'rearrangement':('investigations/invariants','investigations/invariants/rearrangement.pdf',7),
'nets':('investigations/contactnets','investigations/contactnets/nets.pdf',12),
'transport':('investigations/transportclock','investigations/transportclock/transport.pdf',7),
'quantile':('investigations/multiscore','investigations/multiscore/quantile.pdf',6),
'assignment':('investigations/assignment','investigations/assignment/assignment.pdf',8),
'radialmap':('investigations/transportclock','investigations/transportclock/radialmap.pdf',4),
'rays':('investigations/rays','investigations/rays/rays.pdf',4),
'moving':('investigations/rays','investigations/rays/moving.pdf',4),
'integer':('investigations/rays','investigations/rays/integer.pdf',3),
'orientation':('investigations/orientation','investigations/orientation/orientation.pdf',5),
'ceiling':('investigations/adaptive','investigations/adaptive/ceiling.pdf',5),
'fourth':('investigations/interior','investigations/interior/fourth.pdf',4),
'center':('investigations/interior','investigations/interior/center.pdf',4),
'linear':('investigations/orientation','investigations/orientation/linear.pdf',8),
'partial':('investigations/partialsearch','investigations/partialsearch/partial.pdf',8),
'fields':('investigations/patchfields','investigations/patchfields/fields.pdf',6),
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
    for name in sys.argv[1:] or papers:
        verify(name,*papers[name])
