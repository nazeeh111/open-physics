"""Determine the geometry of retained layer switches and rotated domains."""

if not __debug__:
    raise RuntimeError('Verification requires assertions. Disable Python optimization.')

from collections import Counter
from pathlib import Path
import json,sys
import numpy as np
from scipy.spatial import HalfspaceIntersection,ConvexHull
from scipy.spatial.distance import pdist
from perturb import neighbors

def profile(r):
    L=np.array(r['periods']);X=np.array(r['positions']);h=np.array(r['weights'])
    assert abs(np.linalg.det(L)-len(X))<1e-8
    G,c=neighbors(X,L)
    cells=[];faces=Counter();area=0.;edge=1e8
    valences=Counter();vol=0.
    for i,(D,d2,j) in enumerate(G):
        b=.5*(d2+h[i]-h[j])
        assert b.min()>0
        pts=HalfspaceIntersection(np.column_stack((D,-b)),np.zeros(3)).intersections
        assert 2*c*np.linalg.norm(pts,axis=1).max()+np.ptp(h)<c*c
        hull=ConvexHull(pts)
        vol=max(vol,float(abs(hull.volume-1)))
        area+=hull.area
        slacks=b[:,None]-D@pts.T
        assert slacks.min()>-1e-8
        valid=slacks<1e-8
        valences.update(map(int,valid.sum(axis=0)))
        lengths=valid.sum(axis=1)
        cells.append(int(sum(lengths>=3)))
        faces.update(int(z) for z in lengths if z>=3)
        edge=min(edge,float(pdist(pts).min()))
    assert vol<1e-8 and abs(area/len(X)-r['flat'])<1e-8
    return dict(name=r['name'],N=len(X),flat=float(area/len(X)),error=vol,
                simple=set(valences)=={3},shortest=edge,cells=dict(sorted(Counter(cells).items())),
                sides_by_cell=dict(sorted(faces.items())))

def main(out,paths):
    with Path(out).open('x') as file:
        for path in paths:
            rows=[profile(json.loads(line)) for line in Path(path).read_text().splitlines()]
            print(path,'rows',len(rows),'simple',sum(r['simple'] for r in rows),flush=True)
            for r in sorted(rows,key=lambda r:r['flat']):
                print(r['name'],r['N'],format(r['flat'],'.9f'),r['simple'],format(r['shortest'],'.4f'),
                      r['cells'],r['sides_by_cell'],flush=True)
                file.write(json.dumps(r,separators=(',',':'),allow_nan=False)+'\n')
            file.flush()
if __name__=='__main__':main(sys.argv[1],sys.argv[2:])
