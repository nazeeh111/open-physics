"""Reject altered seams, invalid local matrices, a false cycle slope and an altered incidence."""
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path('proofs').resolve()))
import curved,quadratic,sector,binary
def must_reject(label,fn,*a):
    try:fn(*a)
    except AssertionError:print('rejected',label);return
    raise AssertionError('accepted a known bad input '+label)
if not __debug__:raise RuntimeError('Enable assertions')
p,n,q,fans=curved.build('results/fans64.json')
A=fans[0][2];u=(0,p*n,0)
A[u]=(A[u][0]+1,*A[u][1:])
must_reject('one-unit seam change',curved.glue,p,n,q,fans)
must_reject('indefinite form',quadratic.positive,[[4,3],[3,1]])
m=json.loads(Path('proofs/binary.json').read_text());m['rate']+=10**9
must_reject('false cycle floor',binary.verify,m)
d=sector.src();d['oriented_links'][0][1][1]=not d['oriented_links'][0][1][1]
must_reject('edge reversal',sector.geometry,d)
