"""Three-variable exact reduction and an explicit time-independent recovery."""
import json,math
from itertools import product
from scipy.linalg import expm
from scipy.special import expit
from scipy.optimize import brentq
import numpy as np
from compact import Compact,ROOT,entries,sp
from quantum import encoded,op,tensor,I

# syndrome bits are S1, S2, S2*S3 in increasing significance.
# Pauli code uses low nibble for X and high nibble for Z.
corrections=[0,0x22,0x10,0x32,0x02,0x20,0x04,0x30]
def mat(B):
    u=expit(-2*B/3);v=1-u
    return np.array([[-12*u,4*v,0],[2*u,-6,2*v],[0,4*u,-12*v]])
def Fe(B,t):
    a,b,d=expm(mat(B)*t)[:,0]
    return (1+3*a+6*b+d)/4
def word(p):
    return ''.join('IXZY'[((p>>i)&1)+2*((p>>(4+i))&1)] for i in range(4))
def main():
    sys=Compact('tetra')
    assert sys.s==[14,205,126]
    labels=np.array([sys.label(u) for u in corrections])
    assert np.array_equal(labels>>2,np.arange(8))
    synd=[]
    for s in range(8):
        rows=[(q,h&3) for q,h in zip(sys.phys,sys.shifts) if h>>2==s]
        masks=[]
        for k in [1,2,3]:
            masks.append(sum((-1)**((x&k).bit_count()%2) for _,x in rows))
        synd.append(dict(s=s,errors=[word(q) for q,_ in rows],sign_sums=masks,
                         chosen=word(corrections[s]),label=int(labels[s]&3)))
    rng=np.random.default_rng(107363)
    err=0.;rec_err=0.;n=0
    for B in [0.,1.,3.,6.,10.,16.,20.,24.]:
        times=np.r_[0.,1.e-5, .5, 40., np.sort(np.exp(rng.uniform(-9, min(10.,2*B/3),15)))]
        for p,t in zip(sys.solve(B,times),times):
            n+=1
            f=Fe(B,t)
            err=max(err, abs(p.reshape(-1,4).max(axis=1).sum()-f))
            rec_err=max(rec_err,abs(p[labels].sum()-f))
    assert err<1e-8 and rec_err<1e-8
    # Exact algebra of the Jordan-Farhi-Shor generators and their weight-three coset.
    jfs=[0xf,0xf0,0x63] # XXXX, ZZZZ, XYZI
    faces=[jfs[2],jfs[2]^jfs[0],jfs[2]^jfs[1],jfs[2]^jfs[0]^jfs[1]]
    assert sorted(word(p).count('I') for p in faces)==[1]*4
    assert all(not sp(a,b,4) for a,b in product(jfs,repeat=2))
    # Compare commutation pattern of the four faces, allowing independent local axis names.
    for p in [faces,sys.terms]:
        assert all(set(word(q)[i] for q in p)==set('IXYZ') for i in range(4))
    betas=np.arange(1,26,dtype=int)
    times=np.r_[0.,np.geomspace(1.e-3,2.e4,164)]
    scans=[]
    for B in betas:
        u=expit(-2*B/3)
        hit=brentq(lambda t:Fe(B,t)-.90,0,1/u)
        scans.append(dict(budget=int(B),t90=hit,scaled=hit*u,Fe=[float(Fe(B,t)) for t in times]))
    result=dict(max_error=err,tests=n,max_recovery_error=rec_err,correction=synd,scans=scans,
                times=times.tolist(),limit=(3/32)*math.log(15/13),JFS_faces=list(map(word,faces)))
    print(err,rec_err,synd,scans[-1]['scaled'],result['limit'])
    (ROOT/'runs'/'tetra.json').write_text(json.dumps(result,indent=1)+'\n')
if __name__=='__main__':main()
