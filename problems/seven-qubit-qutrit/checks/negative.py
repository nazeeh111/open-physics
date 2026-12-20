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
import forks
import foursets
import path
import cubic
import logical3
import planes
import stars
import supports
import one_short
import pair
import parity
import stabilizers
import subspace
import three
import triangle
import permgroup
import orbit_rank
import cyclic
import five
import spin5
import tomography
import fivepair
import erasure
import neighbors
import auxiliary
import axisfour
import sixmark
import rowfull
import spinrank
import balanced
import hiding
import fourleak
import transmission
import decoder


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
    charge=((0,0),)*5
    reject('invalid marked charge','charge size',rowfull.block,0,charge[:4])
    reject('unknown logical form','test type',rowfull.positive,
           {},12,charge,(0,0),[[1]],Counter())
    reject('negative spectator index','test type',rowfull.positive,
           {},1,charge,(-1,0),[[1]],Counter())
    reject('wrong spectator block length','integer vector',rowfull.positive,
           {},0,charge,(0,1),[[1]],Counter())
    reject('fractional coefficient in direction','integer vector',rowfull.positive,
           {},0,charge,(0,0),[[1.5]],Counter())
    bad=data('spinrank')
    bad['terms'][0][2]='-1'
    reject('negative spin rank multiplier','spin rank multiplier',spinrank.verify,bad)
    bad=data('spinrank')
    bad['terms'].pop()
    reject('omitted spin rank direction','spin rank cancellation',spinrank.verify,bad)
    bad=data('spinrank')
    bad['bound']='-3'
    reject('modified spin rank value','spin rank sign',spinrank.verify,bad)
    reject('phase of a nonidentity Pauli','phase of a nonscalar',spinrank.phase,[1,2])
    shape=((0,0,0,0),(0,0,0),(0,0,0))
    reject('six marked sites with seven cells','diagram',sixmark.add_block,
           0,((7,0,0,0),*shape[1:]),0,[[1]],[])
    reject('unknown spectator list','spectator index',sixmark.add_block,0,shape,3,[[1]],[])
    reject('wrong spectator dimension','integer vector',sixmark.add_block,0,shape,1,[[1]],[])
    reject('nonintegral spectator direction','integer vector',sixmark.add_block,0,shape,0,[[1.5]],[])
    reject('empty incidence sum','incident erasure upper bound',
           erasure.verify,{'tests':[],'eq':[]})
    reject('three edges with no certificate','three neighbors contradiction',
           neighbors.verify,{'tests':[],'eq':[]})
    reject('plane shadow on the retained side','spin support',
           neighbors.shadow,Counter(),'010','0000001',1)
    reject('same-plane two-site shadow','spin support',
           neighbors.shadow,Counter(),'000','1100000',1)
    reject('even retained plane coefficient','odd plane coefficient',
           neighbors.odd,Counter(),[[0,0],[[0,0,0],[1,0,1],[1,0,1]]],1)
    reject('nonpositive incidence test','positive multiplier',
           neighbors.verify,{'tests':[[['star',['A',1,0,0]],[1],0]],'eq':[]})
    reject('missing auxiliary proof','auxiliary word contradiction',
           auxiliary.verify,{'tests':[],'eq':[]})
    reject('auxiliary ordinary single on retained side','Fourier support',
           auxiliary.equation,Counter(),['e','020','0000001'],1)
    reject('ordinary normal and auxiliary on the lost pair','Fourier support',
           auxiliary.equation,Counter(),['e','120','1100000'],1)
    reject('spin of two plane labels at weight two','Fourier support',
           auxiliary.equation,Counter(),['s','000','1100000'],1)
    reject('unavailable reduction through a lost site','retained reduction',
           auxiliary.equation,Counter(),['b','210','1000000'],1)
    reject('invalid auxiliary stack','stacked vector length',
           auxiliary.positive,Counter(),['cup','2',0,0,0,0],[1,1],1)
    reject('rank equation with line labels','rank equation',
           fourleak.equation,Counter(),('t','001','0000000',1),1)
    reject('unavailable triple compression','Fourier equation',
           fourleak.equation,Counter(),('e','000','1110000',1),1)
    reject('mixed plane variance','split scalar',fourleak.scalar,
           Counter(),('D','10',3,0),1)
    reject('negative leakage test','positive weight',fourleak.positive,
           Counter(),('D','00',3,0),[1],-1)
    reject('transmission with purity','plane hypotheses',
           transmission.verify,{'pure':True})
    test=data('decoder')
    test[0][2]='-1'
    reject('negative decoder coefficient','decoder multiplier',decoder.verify,test)
    test=data('decoder')
    test[0][1][0]+=1
    reject('perturbed decoder direction','decoder cancellation',decoder.verify,test)
    reject('missing decoder test','decoder cancellation',decoder.verify,test[1:])
    reject('qubit alternating list','local list',decoder.vectors,2,True,2)
    inp=data('fourthird')
    reject('pure spectrum as general','balanced hypotheses',
           balanced.verify,inp,False,(7,0,-1),2995)
    inp=data('fourpure')
    inp['eq']=[]
    inp['tests']=[]
    reject('empty four-site bound','balanced sign',
           balanced.verify,inp,True,(1,0,0),1041)
    for word in ('0001000','1110000'):
        inp=data('hiding')
        inp['tests']=[]
        inp['eq']=[['z'+word,1]]
        reject('unproved zero '+word,'unsupported vanishing moment',
               hiding.verify,inp)
    inp=data('hiding')
    inp['tests']=[]
    inp['eq']=[]
    reject('missing hiding certificate','hiding sign',hiding.verify,inp)
    inp=data('fivepair')
    inp['pure']=True
    reject('purity in a general plane bound','split and hypotheses',
           fivepair.verify,inp)
    inp=data('fivepair')
    inp['tests']=[]
    inp['eq']=[]
    reject('empty comparison certificate','odd weight bound',
           fivepair.verify,inp)
    ident=[0,1,2,3]
    reject('negative logical weight','logical trace',axisfour.logical,0,
           [(ident,-1)])
    reject('transpose of a three-cycle','logical symmetry',axisfour.logical,1,
           [([1,2,0,3],1)])
    reject('indefinite logical combination','logical square',axisfour.logical,
           0,[(ident,1),([1,0,2,3],2)])
    blank=((0,0,0,0),(0,0,0),(0,0,0))
    reject('wrong tableau dimension','probe coordinates',axisfour.accumulate,
           0,blank,[[1,2]],{})
    inp=data('readincident')
    inp['pure']=True
    reject('extra purity assumption','frame hypotheses',
           tomography.witness,'incident',inp)
    inp=data('readoutside')
    inp['split']=[2,5]
    reject('wrong group sizes','frame hypotheses',
           tomography.witness,'outside',inp)
    tomography.ROWS[5][6]*=-1
    try:
        reject('wrong inverse sign','split inverse',tomography.transforms)
    finally:
        tomography.ROWS[5][6]*=-1
    tomography.LOWER[0]+=1
    try:
        reject('excess tomography margin','logical weight lower bound',
               tomography.bounds)
    finally:
        tomography.LOWER[0]-=1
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
    reject('cubic marker in the wrong slot','equation type or support',
           forks.identity,(Counter(),Counter()),'u','1110000',1)
    reject('reversed leaf inequality','positive multiplier',
           forks.add_test,(Counter(),Counter()),['l'],[1],-1)
    reject('division by a nonconstant leading coefficient','leading term',
           path.remainder,path.z**2,path.t*path.z,1)
    reject('unjustified four-site equation','uncertified support',
           foursets.upper,{'tests':[],'eq':[['1111000',1]]},(1,3,3),[],{})
    reject('exchange of unequal groups','group exchange',
           foursets.upper,{'tests':[],'eq':[]},(1,2,4),[],{},True)
    reject('empty overlap proof','two-set lower bound',
           foursets.two,{'tests':[],'eq':[]},1)
    den,constant,terms=supports.identities[5]
    reject('wrong support bound','split identity',supports.identity,5,
           (den,constant+1,terms))
    reject('nonconstant cubic row','nonconstant overlap',
           cubic.reduce_to_value,[1]*len(three.indices),{})
    reject('forbidden spin equation','equation support',stars.add_equation,
           Counter(),(1,6),'s0000000',1,False)
    reject('negative incident test','nonpositive test weight',
           stars.add_test,Counter(),(1,6),['S',1,1],[1],-1)
    reject('alternation at mixed rank','alternating rank',planes.equation,
           Counter(),('t','010','0000000',1),1,False)
    reject('unjustified projector equality','invalid Fourier row',planes.equation,
           Counter(),('e','000','0000111',1),1,False)
    reject('incomplete stacked probe','stacked vector length',planes.positive,
           Counter(),['cup','1',0,0,0,0],[1],1)
    reject('mixed scalar variance','scalar test',planes.scalar,
           Counter(),('D','01',1,1),1)
    reject('logical gate swap at high weight','swap test',logical3.equation,
           Counter(),('e','000','0000333',1),1)
    reject('logical gate alternation on wrong slots','wedge rank',logical3.equation,
           Counter(),('t','001','0000000',1),1)
    reject('logical gate negative test','positive form',logical3.power,
           Counter(),['sq','000','0000000'],[1],-1)
    reject('logical gate cross term as square','square',logical3.power,
           Counter(),['sq','010','0000000'],[1],1)
    reject('duplicated subgroup member in coset list','cosets',
           permgroup.transport,permgroup.A5,permgroup.D5+(permgroup.D5[0],))
    M=orbit_rank.six_matrices(1)
    u,z=M[permgroup.A5[0]]
    M[permgroup.A5[0]]=u,((z[0]+1,)+z[1:])
    reject('corrupted monomial action','representation property',orbit_rank.check_action,M)
    reject('rank-deficient change of frame','dependent frame',cyclic.full_rank,
           [[(1,0),(1,0)],[(2,0),(2,0)]])
    reject('nonpositive complex determinant','positive pivot',cyclic.positive,
           [[(10,0)],[(3,10),(10,0)]],'two-dimensional control')
    g=data('gauge013')
    g['bases'][0][1].pop()
    reject('wrong weight in the omission','omitted weight',cyclic.replay,
           g['label'],g['proof'],None,g['bases'])
    g=data('gauge013')
    weights,kept,_=g['bases'][0]
    kept.remove(next(j for j in kept if weights[j]==3))
    reject('second omitted coordinate','one omitted coordinate',cyclic.replay,
           g['label'],g['proof'],None,g['bases'])
    reject('singular five-cycle frame','singular frame',five.full_rank,
           [[2,5],[4,10]])
    reject('two omissions without a logical plane','two rows require a plane',
           five.columns,'11014',[[0,0,0],[0,0,1]])
    cuts=[[0,0,next(t for t,(w,_) in enumerate(five.frame(3)) if w==k)] for k in (2,3)]
    reject('cancelling determinant weights','zero determinant winding',
           five.columns,'11002',cuts)
    reject('five-cycle signed index out of range','witness index',
           five.replay,'00001',[[],[1],[-2]])
    reject('inadmissible coupling','spin',spin5.channel,3,3,5,0)
    reject('wrong spectrum for three-factor data','case',spin5.verify,
           root/'spin11023.txt','12012',10**9)
    reject('oversized certificate entry','integer matrix',spin5.triangle,
           '[10000000001]',1)
    with (root/'spin12012.txt').open(encoding='ascii') as src:
        next(src)
        first=json.loads(next(src))
    first[0]=10**10
    reject('corrupted three-factor pivot','pivot',spin5.mixed,
           spin5.modes('12012'),iter([json.dumps(first)]),10**9)
    reject('nonpositive symmetric product','pivot',spin5.positive,
           [[5],[5,5]],'symmetric product')
    print('All mutation tests passed.')


if __name__=='__main__':
    main()
