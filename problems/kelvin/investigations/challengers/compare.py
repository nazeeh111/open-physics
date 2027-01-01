"""Match equal amounts of cell material before comparing total full area."""

if not __debug__:
    raise RuntimeError('Verification requires assertions. Disable Python optimization.')

from pathlib import Path
import json

def read(path):return list(map(json.loads,Path(path).read_text().splitlines()))
def get(r):return r['p2']['cost']
def histogram(r):
    return [r['cells'].get(str(k),0) for k in (12,14,15,16)]

def report():
    C={r['name']:r for r in read('controls.jsonl')}
    R={r['word']:r for r in read('../../results/stacks.jsonl')}
    for tag,v in C.items():
        assert abs(get(v)-get(R[tag]))<1e-9
    base=get(C['S'])
    longest=R['S'*15+'T']
    isolated=longest['N']*(get(longest)-base)
    dense=R['T']['N']*(get(R['T'])-base)
    beta=dense-isolated
    alpha=(isolated-2*beta)/2
    print('two-control coefficients',alpha,beta)
    print('m n cells quadratic area excess over A15 per seam pair total difference at matched counts prediction error per cell')
    for row in read('crossings.jsonl'):
        _,a,b=row['name'].split('-')
        m,n=int(a),int(b)
        control1,control2=R['S'*n+'T'],R['S'*m+'T']
        assert row['N']==8*(m*n+1)+7*(m+n)
        assert row['interactions']['15-15-6']==2*(m+n)-2
        for k in range(4):
            assert histogram(row)[k]+(m*n-1)*histogram(C['S'])[k]==m*histogram(control1)[k]+n*histogram(control2)[k]
        excess=(get(row)-base)*row['N']
        line=m*(get(control1)-base)*control1['N']+n*(get(control2)-base)*control2['N']
        model=2*(m+n)*alpha+(2*(m+n)-2)*beta
        print(m,n,row['N'],format(get(row),'.12f'),format(excess/(m+n),'.9f'),format(excess-line,'.9f'),
              format((model-excess)/row['N'],'.9f'))
        if m==n==1:
            print('cell class, crossing area, parallel area, contribution to total difference')
            for k in (12,14,15):
                left=[cost for typ,cost in zip(row['types'],row['p2']['site_area']) if typ==k]
                right=[cost for typ,cost in zip(C['ST']['types'],C['ST']['p2']['site_area']) if typ==k]
                assert len(left)==2*len(right)
                print(k,format(sum(left)/len(left),'.9f'),format(sum(right)/len(right),'.9f'),
                      format(sum(left)-2*sum(right),'.9f'))
if __name__=='__main__':report()
