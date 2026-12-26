"""Read the actual Lean arrays back independently of their generator."""
from itertools import combinations_with_replacement,product
from pathlib import Path
import json
import re
import sys
import gzip
import hashlib

def require(b,m):
    if not b: raise ValueError(m)

def read(src, folder):
    s=src.read_text()
    n=['00','11','01','02','13','22','33','04','14','44']
    u=['00','11','01','13','33','04','14','44']
    f=[str(i)+str(j) for i,j in combinations_with_replacement(range(5),2)]+['05','06','15','16']
    t=['00','01','03','04','11','12','13','14','33','34','44','06','15','16']
    deg=[1,0,2,0,1,2,1]
    names=[]
    entries=0
    for path in sorted(folder.glob('*.gz')):
        data=json.loads(gzip.decompress(path.read_bytes()))
        c=path.stem
        segment=s.split('\nnamespace '+c+'\n',1)[1].split('\nend '+c+'\n',1)[0]
        require(s.count('\nnamespace '+c+'\n')==1,c)
        bounded=c[0]=='B'
        expected=[]
        for l,order in zip('nd',([n,f] if bounded else [u,t])):
            r=segment.split('def '+l+'Data : Entries := ',1)[1].split('\n\n',1)[0]
            a=json.loads(r.replace('!',''))
            require(len(a)==7 and all(len(row)==7 for row in a),'shape')
            for i,j in product(range(7),repeat=2):
                label=str(min(i,j))+str(max(i,j))
                require(a[i][j]==a[j][i],(c,'symmetric',l,i,j))
                require(label in order or a[i][j]==0,(c,'support',i,j))
                require(bounded or deg[i]+deg[j]<=2 or a[i][j]==0,(c,'sparse',i,j))
                entries+=1
            expected+=[a[int(k[0])][int(k[1])] for k in order]
        val=int(re.search(r'def skewNumerator : ℤ := (-?\d+)',segment)[1])
        if bounded:require(val==0,c)
        else:expected.append(val)
        require(expected==data['coefficients'] and data['common']==10**13,(c,'coefficients'))
        bounds=[int(re.search('def '+t+r' : ℝ := (\d+) / 100000000\b',segment)[1]) for t in "xze"]
        require(bounds==(data['bounds'] if bounded else [0,*data['bounds'],0]),(c,'band'))
        names.append(c)
    require(len(names)==len(set(names))==s.count('def statement : Prop')==77,'count')
    print('Read back',len(names),'headers,',entries,'matrix entries and all band and skew parameters.')
    print(hashlib.sha256(src.read_bytes()).hexdigest(),src.name)

if __name__=='__main__':
    read(Path(sys.argv[1]),Path(sys.argv[2]))
