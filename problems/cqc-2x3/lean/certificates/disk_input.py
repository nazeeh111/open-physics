"""Read the coefficients of the records for the independent integer check.

The Lean tests refer to the original record names and do not use this file.
"""
import re
from functools import lru_cache

def require(test,msg):
    if not test:
        raise ValueError(msg)

@lru_cache(None)
def tables(project):
    def text(name):return (project/'CQC'/(name+'.lean')).read_text()
    labels = re.findall(r'\| \.([TU]\d\d) => (\d+)',text('TileIndex').split('def indexFree')[1])
    idx={k:int(v) for k,v in labels}
    endpoints={k:int(v) for k,v in re.findall(r'\| \.([TU]\d\d) => (\d+)',text('FifthLabels').split('def endpoint')[1].split('def delta')[0])}
    catalog=text('RectCatalog')
    result=[]
    require(len(idx)==33 and set(idx)==set(endpoints) and set(idx.values())==set(range(33)),'labels')
    for name,i in idx.items():
        block=catalog.split('namespace '+name+'\n')[1].split('end '+name)[0]
        mat=block.split('def dData : Entries := ![')[1].split(']]')[0]
        row=mat.split('![')[2].split(']')[0]
        require(len(row.split(','))==7, 'D row')
        result.append((i,endpoints[name],int(row.split(',')[2])))
    return result

def atom(project,bank,z0,z1):
    coeff=[[0]*4 for _ in range(2)]
    for i,end,d in tables(project):
        for j in range(4):
            w=(bank>>((4*i+j)*128+2*42))%2**42
            require(not w or end<=z0 or z1<=end, 'active pivot crossing')
            pos=end<=z0
            coeff[0 if pos else 1][j]+=w*d*(10**8+end if pos else 10**8-end)
    def dyadic(a):
        value=a*2**43
        return value//10**32,-((-value)//10**32)
    return [' '.join(str(z) for a in row for z in dyadic(a)) for row in coeff]

def read(body,project):
    header=re.search(r'⟨⟨(\d+),(\d+),(\d+),(\d+)⟩,\.(\w+),',body)
    a,b,c,d,k=header.groups()
    width={'bounded':54,'tail':24,'unrestricted':47}[k]
    raw,word=re.findall(r'0x[0-9a-f]+',body)
    data=int(word,16)
    require(data.bit_length()<=4*width*64,'width')
    def val(j):
        x=(data>>(j*64))%(1<<64)
        return -(x//2) if x%2 else x//2
    rows=[' '.join(str(val(4*i+j)) for j in range(4)) for i in range(width)]
    if k=='unrestricted':
        rows+=atom(project,int(raw,16),int(c),int(d))
    return ' '.join([a,b,c,d,str(width)])+'\n'+'\n'.join(rows)+'\n'

def cases(source,project):
    for f in sorted(source.glob('Record???.lean')):
        for tag,row in re.findall(r'def r([BTU]\d\d_\d{4}) : Entry :=\s*([^\n]+\n[^\n]+\n[^\n]+)',f.read_text()):
            yield tag,read(row,project)
