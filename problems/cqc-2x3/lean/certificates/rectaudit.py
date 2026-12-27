"""An independent integer readback of the generated rectangle data.

This optional audit uses only the Python standard library. It imports none
of the generator or checker code. The proof itself uses the Lean kernel.
"""
from pathlib import Path
import argparse
import ast
import gzip
import json
import re

HERE = Path(__file__).resolve().parent
DATA = HERE.parent.parent/'checks'/'cover'/'grams'
CATALOG = HERE.parent/'CQC'/'RectCatalog.lean'
IDS = [f'{s}{j:02d}' for s,k in (('B',44),('T',9),('U',24)) for j in range(1,k+1)]


def require(test, why):
    if not test:
        raise ValueError(why)


def literal(s, name, ty):
    head = f'def {name} : {ty} := '
    require(s.count(head)==1, ('definition count',name))
    return re.split(r'\n(?:\n|def )',s.split(head)[1],maxsplit=1)[0].strip()


def unpack(s, name, n, width):
    source = literal(s,name,'List ℕ')
    require(re.fullmatch(r'\[\s*0x[0-9a-f]+(?:,\s*0x[0-9a-f]+)*\]',source),name)
    words = [int(q,16) for q in source[1:-1].split(',')]
    require(len(words)==n,(name,'length'))
    half = 1 << (width-1)
    out = []
    for word in words:
        row = []
        for _ in range(n):
            row.append((word & (2*half-1))-half)
            word >>= width
        require(word==0,(name,'extra digits'))
        out.append(row)
    return out


def residual(h, cols):
    # The witness is lower triangular. Check every distinct residual
    # entry via ordinary dot products and strict diagonal dominance.
    m = len(h)
    lower = list(zip(*cols,strict=True))
    costs = [0]*m
    diagonal = []
    peak = 0
    for i,row in enumerate(lower):
        require(not any(row[i+1:]),'triangular factor')
        for j in range(i,m):
            r = h[i][j] - sum(a*b for a,b in zip(row[:i+1],lower[j][:i+1],strict=True))
            if i==j:
                diagonal.append(r)
                r -= 1<<109
            else:
                costs[i] += abs(r)
                costs[j] += abs(r)
            peak = max(peak,abs(r))
    require(peak < 1<<100,'residual entry')
    margin = min(t-u for t,u in zip(diagonal,costs,strict=True))
    require(margin > 0,'row dominance')
    return peak,margin


def check_image(h,basis,full,key,i):
    require(len(full)==len(basis) and all(len(row)==len(basis) for row in full),'image dimensions')
    for u,a in enumerate(basis):
        for v,b in enumerate(basis):
            # S is stored by columns here. Compare with S^T H S entrywise.
            require(full[u][v]==sum(x*y*h[j][k] for j,x in a for k,y in b),
                    ('congruence',key,i,u,v))


def check_form(key, i, tri, source, s):
    m = len(tri)
    n = (135 if key[0]=='B' else 105) if i<4 else 90
    h = unpack(s,'rows',m,224)
    cols = unpack(s,'proofColumns',m,100)
    full = unpack(s,'fullRows',n,224)
    div = 1 if i<4 else 5**10
    for j,row in enumerate(tri):
        require(len(row)==m-j, 'shape')
        for k,t in enumerate(row,j):
            require(type(t) is int and h[j][k]==h[k][j] and div*h[j][k]==(t<<80),
                    ('input',key,i,j,k))
    peak,margin = residual(h,cols)
    basis = ast.literal_eval(literal(s,'basis',f'Columns {m}'))
    want = [[] for _ in range(n)]
    require(len(source)==m,'source rows')
    for j,row in enumerate(source):
        for col,v in row:
            require(0<=col<n and type(v) is int,'image index')
            want[col].append((j,v))
    require(want==basis and all(sum(abs(v) for _,v in b)<=64 for b in basis),'image map')
    check_image(h,basis,full,key,i)
    return peak,margin,m*m,n*n


def check_coefficients(k, head, terminal, d):
    a,b = d['scales'][:2]
    require(a>0 and b>0 and a%10**6==b%10**6==0,'positive cents')
    a,b = a//10**6, b//10**6
    mul = d['den']
    require(mul>0 and d['common']==10**13,'coefficient units')
    scale = [10**4*a,10**4*b,100*a*a,100*b*b,100*a*b,a*a*b,a*b*b]
    for var in 'nd':
        def tab(body,name):
            q = json.loads(literal(body,name,'Entries').replace('!',''))
            require(len(q)==7 and all(len(row)==7 for row in q),'coefficient shape')
            return q
        base = tab(head,var+'Data')
        rescaled = tab(terminal,var+'p')
        for u,row in enumerate(base):
            for v,z in enumerate(row):
                require(12*10**25*rescaled[u][v] == -mul*z*scale[u]*scale[v],
                        ('rescale',k,var,u,v))
    skew = int(re.search(r'def skewNumerator : ℤ := (-?\d+)',head)[1])
    q = int(literal(terminal,'kp','ℤ'))
    require(12*10**25*q==-mul*skew*a*a*b*b*10000,('skew',k))
    require(terminal.count(f'Fits {a} {b} {mul} ')==3,('checks',k))


def prices(folder):
    # Locate every price from its namespace, independently of the generator's grouping.
    extracted = {}
    for f in sorted(folder.glob('RectPrice*.lean')):
        source = f.read_text()
        for tag,body in re.findall(
            r'\nnamespace CQC\.Cover\.Boxes\.Fixed\.([BTU][0-9]{2})\n(.*?)'
            r'\nend CQC\.Cover\.Boxes\.Fixed\.\1\n', source, re.S
        ):
            require(tag in IDS and tag not in extracted,('duplicate or foreign label',tag))
            extracted[tag] = body
    return extracted


def check(k,folder,catalog,terminal):
    d = json.loads(gzip.decompress((DATA/(k+'.gz')).read_bytes()))
    require(d['id']==k and len(d['forms'])==(10 if k[0]=='B' else 7),'form count')
    gram = (folder/('RectGram'+k+'.lean')).read_text()
    head = catalog.split('\nnamespace '+k+'\n')[1].split('\nend '+k+'\n')[0]
    check_coefficients(k,head,terminal,d)
    answers = []
    for i,(basis,tri) in enumerate(d['forms']):
        lab = f'CQC.Cover.Packed.Gram{k}Block{i}'
        require(gram.count('namespace '+lab+'\n')==2,'two proof sections')
        sections = gram.split('namespace '+lab+'\n')[1:]
        body = '\n'.join(q.split('\nend '+lab+'\n')[0] for q in sections)
        answers.append(check_form(k,i,tri,basis,body))
    return answers


def controls():
    # Tiny exact and singular cases. A singular full image is legitimate.
    unit = 1<<109
    require(residual([[unit]],[[0]])==(0,unit),'one dimension')
    require(residual([[unit+1,1],[1,unit+1]],[[1,1],[0,0]])==(0,unit),'two dimensions')
    def reject(fn,reason):
        try:
            fn()
        except ValueError as e:
            require(reason in str(e),(e,reason))
        else:
            raise ValueError(('false positive',reason))
    reject(lambda: residual([[0]],[[0]]),'residual entry')
    reject(lambda: residual([[unit,0],[0,unit]],[[0,0],[1,0]]),'triangular factor')
    reject(lambda: unpack('def rows : List ℕ := [0x100]', 'rows',1,8),'extra digits')
    model = [[(0,1)],[(0,-1)]]
    check_image([[unit]],model,[[unit,-unit],[-unit,unit]],'singular',0)
    check_image([[unit]],[[],[]],[[0,0],[0,0]],'zero',0)
    reject(lambda: check_image([[unit]],model,[[unit,0],[-unit,unit]],'altered',0),
           'congruence')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path,help='output of fixed_catalog.py')
    parser.add_argument('--only',choices=IDS,nargs='+',metavar='CASE')
    args = parser.parse_args()
    controls()
    ids = args.only or IDS
    require(len(ids)==len(set(ids)),'duplicate case')
    catalog = CATALOG.read_text()
    stats = []
    price = prices(args.directory/'CQC')
    require(set(ids).issubset(price), 'missing price')
    for k in ids:
        result = check(k,args.directory/'CQC',catalog,price[k])
        stats.extend(result)
        print(k,len(result),'forms verified',flush=True)
    peak,margin,small,full = zip(*stats,strict=True)
    print(len(ids),'cases',len(stats),'forms',sum(small),'input entries',sum(full),'image entries')
    print('Max residual after reserve',max(peak))
    print('Min diagonal dominance margin',min(margin))
    print(98*len(ids),'rescaled entries and',len(ids),'skew checks')


if __name__=='__main__':
    main()
