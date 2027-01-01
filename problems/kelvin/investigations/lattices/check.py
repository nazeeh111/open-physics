"""Cross-check archived numerical inputs and the exact calculation endpoints.
Use --films to recompute the two film ledgers with the project solver.
"""
import argparse
import json
import re
from pathlib import Path

def rows(name):
    records=[json.loads(line) for line in Path(name).read_text().splitlines()]
    table={r['name']:r for r in records}
    assert len(table)==len(records)
    return table

def endpoints(branch_file,inputs):
    text=Path(branch_file).read_text()
    parts=re.split(r'^(?:uniform|alternating) tilts$',text,flags=re.M)
    assert len(parts)==3
    for block,names,target in zip(parts[1:],[('A15','uniform-plus','uniform-minus'),
                                         ('A15','alternating','alternating')],[3,7/4]):
        match=re.search(r"(\d+) boxes, 0 failures, denominator (\d+), minimum sign (\d+), F'' numerators \[(\d+),(\d+)\]",block)
        boxes,q,slack,lo,hi=map(int,match.groups())
        assert boxes==8192 and slack>0 and hi>=lo>target*q
        values=re.findall(r'area numerators \[(\d+),(\d+)\]',block)
        assert len(values)==3
        for name,(a,b) in zip(names,values):
            value=inputs[name]['flat']
            assert int(a)/q<value<int(b)/q,(name,value,int(a)/q,int(b)/q)
    print('Six interval endpoints agree with the numerical power diagrams.')

def check_films(results,inputs,replay):
    for name,row in results.items():
        assert row['N']==inputs[name]['N']
        assert abs(row['flat']-inputs[name]['flat'])<1e-9
        assert sum(map(int,row['cells'].values()))==row['N']
        assert sum(int(k)*int(v) for k,v in row['cells'].items())==2*sum(row['faces'].values())
        if replay:
            from relax import prepare,solve
            current,raw=prepare(row)
            for key in ('cells','faces'):
                assert {str(k):v for k,v in current[key].items()}==row[key]
        if 'issue' in row:
            assert name=='reciprocal' and 'oversized step' in row['issue']
            if replay:
                try:solve(raw,1,False)
                except ArithmeticError as error:assert str(error)=='oversized step'
                else:raise AssertionError('Revisit the recorded direct rejection.')
            print(name,'direct step rejected',flush=True)
            continue
        for p in (1,2):
            data=row['p'+str(p)]
            assert data['residue']<1e-9 and data['volume_error_q11']<1e-8
            assert data['quadrature_change']<1e-8 and data['cone_coeff_min']>0
            assert abs(sum(data['site_area'])/row['N']-data['area_q11'])<1e-8
            if replay:
                other=solve(raw,p,False)
                assert abs(other['area_q11']-data['area_q11'])<1e-8
                assert abs(other['cone_coeff_min']-data['cone_coeff_min'])<1e-6
        print(name,format(row['p2']['area_q11'],'.12f'),flush=True)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Verification requires assertions. Disable Python optimization.')
    parser=argparse.ArgumentParser()
    parser.add_argument('--films',action='store_true')
    parser.add_argument('--branch',default='branch.txt')
    args=parser.parse_args()
    cubic=rows('cubic.jsonl')
    pairs=rows('pairs.jsonl')
    assert len(cubic)==66
    assert len(rows('rotate.jsonl'))>0
    assert all(r['A15_displacement']<1.1e-8 for k,r in pairs.items() if k.endswith('-free'))
    endpoints(args.branch,{**cubic,**pairs})
    main=rows('films.jsonl')
    assert main['Pa3-2_2_3-149']['cells']=={'13':32,'16':8}
    assert main['Pa3-2_2_3-149']['faces']=={'4':24,'5':192,'6':56}
    check_films(main,cubic,args.films)
    check_films(rows('pair-films.jsonl'),pairs,args.films)
    print('Checked archived records.' if not args.films else 'Recomputed all film comparisons.')
