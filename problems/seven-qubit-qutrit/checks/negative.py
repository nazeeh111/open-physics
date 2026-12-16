"""Fault-injection tests. No data file is written."""
from collections import Counter
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
sys.path.insert(0,str(root))
import check
import candidate
import degree6
import degree8
import supports
import one_short
import pair
import parity
import stabilizers
import subspace
import three
import triangle


def data(name):
    return json.loads((root/(name+'.json')).read_text())


def reject(name, expected, function, *args):
    try:
        function(*args)
    except ValueError as err:
        if expected not in str(err):
            raise
        print('Rejected',name,flush=True)
        return
    raise ValueError('accepted corrupt '+name)


def main():
    g,v=next(iter(check.load().items()))
    v[0][3]+=1
    reject('graph coefficient','coefficient mismatch',check.replay,g,v)
    G=check.decode(g)
    L=data('subspace')[str(g)]
    cases={int(b):s for b,s in L['cases'].items()}
    first=next(b for b,steps in cases.items() if steps)
    reject('missing elimination','uncertified minors',
           subspace.verify_case,check.products(G),first,[])
    del cases[first]
    reject('incomplete orbit list','incomplete line coverage',subspace.cover,G,cases,L['loops'])
    terms=data('three')['v']
    terms[0][2]='-1'
    reject('negative moment weight','nonpositive coefficient',three.bound,'v',terms,{})
    t=data('pair')
    t['tests'][0][2]='-1'
    reject('invalid pair weight','test multiplier',pair.upper,2,{(1,0):1,(2,0):1},t)
    reject('invalid parity weight','positive form',parity.add_test,Counter(),['sq'],[1],-2)
    reject('malformed outcome probe','invalid vector',triangle.test,Counter(),'a','111',1,0,[[1]])
    d=data('fixed0')
    d['gen'][0][1]=d['gen'][0][0]
    masks,low=stabilizers.canonical(0)
    reject('singular quotient generator','permutation of test set',
           stabilizers.symmetry,d,masks,low)
    W=[x[:3] for x in one_short.signs('one')]
    W[0][0]*=-1
    reject('flipped amplitude','not an isometry',one_short.verify,W)
    X=[[[1,0],[0,1],[0,0]] for _ in range(128)]
    reject('zero column','zero column',candidate.inspect,X)
    X[0][2][1]=1
    reject('dependent complex columns','nonorthogonal',candidate.inspect,X)
    reject('negative three-copy direction','negative pivot',
           degree6.rank_psd,[[1,3],[3,8]])
    a=2**1700
    reject('one-unit indefinite perturbation','nonpositive lower pivot',
           degree8.rank_psd,[[a,a],[a,a-1]])
    reject('asymmetric four-copy input','raw transpose',degree8.raw_symmetry,
           {bytes([0]*6+[2]):1,bytes([0]*6+[4]):0})
    den,constant,terms=supports.identities[5]
    reject('wrong support bound','split identity',supports.identity,5,
           (den,constant+1,terms))
    print('All mutation tests passed.')


if __name__=='__main__':
    main()
