"""Embed the recorded simulation outputs in a portable, offline supplement."""
from pathlib import Path
import json, math
ROOT=Path(__file__).resolve().parents[1]
def load(name):return json.loads((ROOT/'runs'/(name+'.json')).read_text())
def contact_figure():
    """Extract actual contact coordinates and incidence lists. Embed no raw histories."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("geometry", ROOT/"experiments"/"contacts.py")
    geom = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(geom)
    grid = geom.Device(2,1)
    grid.prune()
    n = len(grid.where)
    sx,sz = [geom.transpose(checks,n) for checks in (grid.stars,grid.faces)]
    hot = [i for i in range(n) if len(sx[i])==len(sz[i])==3]
    q = min(hot)
    assert n==17244 and q==834 and len(hot)==48
    bands = [[[i,key] for i,(_,key) in enumerate(a) if key and a[i-1][1]!=key]
             for a in grid.axis]
    corners = {(x+i,y+j,0) for x,u in bands[0] for y,v in bands[1] if u!=v
               for i in (0,2) for j in (0,2)}
    assert {grid.where[i] for i in hot} == corners
    rows,cols = sorted(sx[q]),sorted(sz[q])
    a,b = [grid.stars[i]-{q} for i in rows],[grid.faces[i]-{q} for i in cols]
    def one(s):
        value, = s
        return value
    matrix = [[one(x&z) for z in b]+[one(x.difference(*b))] for x in a]
    matrix.append([one(z.difference(*a)) for z in b])
    assert len(set(sum(matrix,[])))==15
    return dict(size=grid.L, bands=bands, sites=[grid.where[i][:2] for i in hot],
                q=q, rows=rows, cols=cols, cells=matrix)


def thermal_scores():
    data=load("decoding")
    scores={}
    for device in data["devices"]:
        table={}
        for arm in device["series"]:
            endpoints=[]
            for point in arm["points"]:
                x=[int(c,16) for c in point["outcomes"]]
                endpoints.append([[sum(v//4==k for v in x) for k in range(4)],
                                  [sum(v%4==k for v in x) for k in range(4)]])
            table[str(arm["beta_delta_log2"])]=endpoints
        scores[device["model"]]=dict(n=device["qubits"], scores=table)
    return dict(devices=scores,times=data["times"],trials=data["trials"])

def assemble():
    traces=[x for x in load('haah')['torus'] if 'trace' in x]
    sheets=load('tapes')['images']
    for row in traces:
        t=row['trace']
        assert t['word_length']==len(t['sequence'])
        state=word=0
        for j,w in t['sequence']:
            word^=1<<j
            state^=int(t['flip_masks'][j],16)
            assert state.bit_count()==w
        assert not state and word==int(t['logical'],16) and word.bit_count()==t['weight']
    for row in sheets:
        assert row['L']==64
        for f in row['frames']:
            assert sum(a!=b for a,b in zip(''.join(row['frames'][0]['rows']),''.join(f['rows']),strict=True))==f['wrong']
    paired=[r for r in load('reversal')['rows'] if r['group']=='paired']
    match=load('criterion')['matched']
    assert [(r['betaJ'],r['model']) for r in match]==[(b,m) for b in [4,8,10,12,14,16,18,20] for m in ['ising','tetra']]
    assert len(paired)==15 and all(len(r['samples'])==16 for r in paired)
    for m in range(0,len(paired),3):
        triple=paired[m:m+3]
        assert [r['h'] for r in triple]==[0,0.125,0.25]
        assert len({(r['L'],r['seed'],r['target_events']) for r in triple})==1
        assert all(r['beta']==.94 and r['slow_rate']==1e-7 for r in triple)
    slabs=load('layers')
    panels=[row for row in slabs['rows'] if row['group']=='paired']
    assert len(panels)==68 and len(slabs['times'])==16
    for row in panels:
        assert len(row['frames'])==16
        for e,s0,s1 in row['frames']:
            if row['seed']==727181:
                assert all(len(s[3])==row['L']**2 and set(s[3])<={'1','0'} for s in (s0,s1))
    def port(j):
        if not j:return 1.
        k=2**min(j,12)
        return (1+(2*k+1-4/(k+2))*(math.comb(k,k//2)/2**k))/(3*k)
    finite=load('address')['finite']
    assert [x['b'] for x in finite]==list(range(2,19,2))
    ports=dict(finite=finite,uniform=[port(j) for j in range(19)])
    text=(ROOT/'demo'/'source.html').read_text()
    assert text.count('__DATA__')==1
    data=json.dumps(dict(contact=contact_figure(),thermal=thermal_scores(),
                         ports=ports,lattices=traces,sheets=sheets,match=match,paired=paired,slabs=dict(times=slabs["times"],rows=panels)),separators=(',',':'))
    assert '<' not in data
    return text.replace('__DATA__',data)
if __name__=='__main__':
    doc=assemble()
    (ROOT/'demo'/'index.html').write_text(doc)
    print(len(doc),'characters')
