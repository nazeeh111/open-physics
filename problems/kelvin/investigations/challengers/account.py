"""Compare integer endpoints from the four freshly verified records."""

if not __debug__:
    raise RuntimeError('Verification requires assertions. Disable Python optimization.')

from pathlib import Path
import json,sys

def account(path):
    data={}
    for line in Path(path).read_text().splitlines():
        tag,contents=line.split(' ',1)
        name=Path(tag).name.removesuffix('.json.gz')
        assert name not in data
        data[name]=json.loads(contents)
    A,P,X,B=(data[k] for k in ('S','ST','cross-1-1','cross-3-3'))
    D=10**12
    assert all(r['denominator']==D for r in data.values())
    assert X['cells']==2*P['cells']==30
    assert X['types']=={'12':10,'14':16,'15':4}
    assert X['sides']=={'5':180,'6':22}
    for key in ('types','sides'):
        assert X[key]=={k:2*v for k,v in P[key].items()}
    assert X['hexagons_15_15']==2 and P['hexagons_15_15']==2
    assert X['neighbors_15_of_12']=={'2':8,'4':2}
    assert P['neighbors_15_of_12']=={'0':1,'2':2,'4':2}
    print('All reported differences use denominator',D)
    saving=(P['lower']-X['upper'],P['upper']-X['lower'])
    assert saving[0]>1305000000
    print('parallel minus crossing per cell',*saving)
    for k in ('12','14','15'):
        a,b=P['areas_by_type'][k]
        c,d=X['areas_by_type'][k]
        print('crossing minus two parallel periods, cells of type',k,c-2*b,d-2*a)
        if k=='12':assert d-2*a < -48300000000
        else:assert c>2*b
    for r in (A,P,X,B):
        assert r['lower']>5288330000000
    print('crossing excess per triangle pair at 30 sites',
          15*(X['lower']-A['upper']),15*(X['upper']-A['lower']))
    print('parallel excess per triangle pair',
          15*(P['lower']-A['upper']),15*(P['upper']-A['lower']))
if __name__=='__main__':
    account(sys.argv[1])
