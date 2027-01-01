"""Exercise the curved verifier on unit cubes and on an exact nonzero transfer."""

if not __debug__:
    raise RuntimeError('Verification requires assertions. Disable Python optimization.')

from copy import deepcopy
from decimal import Decimal,localcontext
from certify import certify

def box(widths):
    L=sum(widths)
    periods=[[L,0,0],[0,4,0],[0,0,4]]
    boundaries=[];sites=[]
    def midpoint(x,y):
        assert all((a+b)%2==0 for a,b in zip(x,y))
        return [(a+b)//2 for a,b in zip(x,y)]
    def face(i,j,axis,position,sign,t,start,end):
        a,b=(axis+1)%3,(axis+2)%3
        if sign<0:a,b=b,a
        seq=[]
        for u,v in ((0,0),(1,0),(1,1),(0,1)):
            q=[0]*3;q[axis]=position
            q[a]=(start,end)[u][a]
            q[b]=(start,end)[v][b]
            seq.append(q)
        c=midpoint(seq[0],seq[2])
        ring=[[u,midpoint(c,u),midpoint(u,v)] for u,v in zip(seq,seq[1:]+seq[:1])]
        boundaries.append([i,j,*t,c,ring])
    x=0
    for i,w in enumerate(widths):
        start,end=(x,0,0),(x+w,4,4)
        sites.append(midpoint(start,end))
        if i==0:face(0,len(widths)-1,0,0,-1,[-1,0,0],start,end)
        if i+1<len(widths):face(i,i+1,0,x+w,1,[0,0,0],start,end)
        face(i,i,1,0,-1,[0,-1,0],start,end)
        face(i,i,2,0,-1,[0,0,-1],start,end)
        x+=w
    return dict(periods=periods,sites=sites,faces=boundaries)

def encloses(r,value):
    assert r['lower']<=value*r['denominator']<=r['upper'],(r,value)

def rejects(doc):
    try:certify(doc)
    except AssertionError:return
    raise AssertionError('accepted a broken boundary')

if __name__=='__main__':
    cube=box([4])
    encloses(certify(cube),6)
    # Two boxes 12 x 4 x 4 and 16 x 4 x 4 are equalized by replacing one
    # shared square by a pyramid of height 6. Its slant height is sqrt(40).
    with localcontext() as ctx:
        ctx.prec=60
        exact=(240+8*Decimal(40).sqrt())/Decimal(224)**(Decimal(2)/3)
        check=certify(box([12,16]))
        encloses(check,exact)
        print('unit cube and nonzero transfer pass',check)
    bad=deepcopy(cube);bad['faces'].pop();rejects(bad)
    bad=deepcopy(cube);bad['faces'][0][-1][0][2][0]+=1;rejects(bad)
    bad=deepcopy(cube);bad['faces'][1][-1].reverse();rejects(bad)
    bad=deepcopy(cube);bad['sites'][0][0]=-10;rejects(bad)
    print('rejected a missing wall, a broken rim, reversed orientation and an exterior site')
