"""A matched comparison at 186 cells using only certified endpoint arithmetic."""
from pathlib import Path
import sys,json

if not __debug__:
    raise RuntimeError('Verification requires assertions. Disable Python optimization.')


def read(paths):
    result={}
    for path in paths:
        for line in Path(path).read_text().splitlines():
            tag,body=line.split(' ',1)
            name=Path(tag).name.removesuffix('.json.gz')
            record=json.loads(body)
            assert name not in result
            assert record['denominator']==10**12
            assert 5288330000000<record['lower']<=record['upper']
            result[name]=record
    return result


def compare(records):
    x,a,p=[records[t] for t in ('cross-3-3','S','SSST')]
    assert x['cells']==122 and p['cells']==31 and a['cells']==8
    assert x['cells']+8*a['cells']==6*p['cells']==186
    for key in ('types','sides'):
        totals={k:x[key].get(k,0)+8*a[key].get(k,0)
                for k in sorted(set(a[key])|set(x[key]))}
        assert totals=={k:6*v for k,v in p[key].items()}
        print('matched',key,totals)
    assert x['hexagons_15_15']+8*a['hexagons_15_15']==10
    assert 6*p['hexagons_15_15']==12
    lower=186*p['lower']-122*x['upper']-64*a['upper']
    upper=186*p['upper']-122*x['lower']-64*a['lower']
    assert 39*10**9<lower<=upper<42*10**9
    print('parallel minus mixed total x 10^12',lower,upper)
    print('parallel minus mixed per cell x 10^12',lower//186,-((-upper)//186))
    for k in ('12','14','15'):
        s,t=p['areas_by_type'][k]
        b,c=a['areas_by_type'].get(k,(0,0))
        e,f=x['areas_by_type'][k]
        print('total saving on',k,'x 10^12',6*s-8*c-f,6*t-8*b-e)


if __name__=='__main__':
    compare(read(sys.argv[1:]))
