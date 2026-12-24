"""Reject altered proof data. No file is changed."""
import copy
import json
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))

import cover
import gap
import support
from linear import require


def reject(fn,*args,reason):
    try:
        fn(*args)
    except ValueError as error:
        require(reason in str(error), "unexpected rejection "+str(error))
        return 1
    raise ValueError("an altered certificate was accepted")


def main():
    count = 0
    for name in cover.cases:
        obj = json.loads((HERE/(name+'.json')).read_bytes())
        bad = copy.deepcopy(obj)
        bad['constant'] += 1
        count += reject(cover.verify,name,bad,reason="nonzero residual")
        bad = copy.deepcopy(obj)
        bad['tests'][0][0] *= -1
        count += reject(cover.verify,name,bad,reason="nonpositive weight")
        bad = copy.deepcopy(obj)
        bad['tests'] = bad['tests'][1:]
        count += reject(cover.verify,name,bad,reason="nonzero residual")
        bad = copy.deepcopy(obj)
        bad['constant'] = 0
        count += reject(cover.verify,name,bad,reason="positive scale")
    data = json.loads((HERE/'gap.json').read_bytes())
    count += reject(gap.check_intervals,data[1:],reason="missing interval")
    for case in data:
        count += reject(gap.verify,case['interval'],['l99'],reason="bad inequality")
        count += reject(gap.verify,case['interval'],[['g',[1]]],reason="bad spacing vector")
    count += reject(gap.verify,data[0]['interval'],data[0]['tests'][1:],
                    reason="target outside the certified span")
    count += reject(gap.verify,[0,2,1],data[0]['tests'],reason="bad interval")
    count += reject(cover.matrix_test,['d','000',1,0],[1,1],6,reason="test type")
    count += reject(cover.test_row,['A',0,1,3],1,reason="mixed means")
    data = json.loads((HERE/'support.json').read_bytes())
    support.check(data)
    for field,reason in (('value','margin mismatch'),('radius','margin mismatch'),
                         ('scale','margin mismatch'),('rank','wrong rank')):
        bad = copy.deepcopy(data)
        bad[field] += 1
        count += reject(support.check,bad,reason=reason)
    bad = copy.deepcopy(data)
    bad['positive'][0][-1] *= -1
    count += reject(support.check,bad,reason='test weight')
    count += reject(support.relation,'PXP','0000011',reason='unsupported transition')
    count += reject(support.relation,'XSP','0000001',reason='unsupported transition')
    count += reject(support.positive,'tS',0,0,(1,),reason='permutation type')
    count += reject(support.positive,'cX',2,1,(1,1),reason='vector length')
    print('Rejected',count,'changes to certificates or test definitions.')


if __name__=='__main__':
    main()
