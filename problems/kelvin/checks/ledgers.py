"""Cross-check the numerical ledgers. No claim of interval verification for these records."""
from pathlib import Path
import json,math
if not __debug__:
    raise RuntimeError('Verification requires assertions. Disable Python optimization.')
def rows(p):return list(map(json.loads,Path('results/'+p).read_text().splitlines()))
def bits(w):
    t=''.join(str(int(c.isupper()!=w[j-1].isupper()))+str(int(c.upper()=="T")) for j,c in enumerate(w))
    t=t[:(t+t).index(t,1)]
    return min(s[j:]+s[:j] for s in [t,t[::-1]] for j in range(len(t)))
a=rows('stacks.jsonl')
assert len(a)==len({r['word'] for r in a})==133 and a[0]['word']=='bcc'
assert [sum(r['set']==s for r in a) for s in ['train','test','control']]==[105,27,1]
for r in a:
    n=r['N'];assert len(r['types'])==n and sum(r['cells'].values())==n
    for k in ['p1','p2']:
        u=r[k];assert u['volume_error']<1e-8 and u['lowest_sample']>0 and u['residue']<1e-9
        assert abs(u['cost']-math.fsum(u['site_area'])/n)<1e-10
assert min(a,key=lambda r:r['p2']['cost'])['word']=='S'
assert min(a[2:],key=lambda r:r['p2']['cost'])['word']=='S'*15+'T'
t=json.loads(Path('results/quotient.json').read_text())
assert t['flags']==687888 and len(t['groups'])==107
assert sorted(w for g in t['groups'] for w in g['words'])==sorted(r['word'] for r in a[1:])
assert all(g['code']==[bits(w)] for g in t['groups'] for w in g['words'])
assert len({bits(r['word']) for r in a if r['set']=='train'})==85
cert=json.loads(Path('proofs/binary.json').read_text());base=a[1]['p2']['cost']
seen=set();E=[]
for r in a[1:]:
    z=bits(r['word'])
    if z in seen:continue
    seen.add(z)
    n=4*len(z)-z.count('1')
    pred=sum(cert['cost'][min(s,s[::-1])] for i in range(len(z)) if (s:=(z*5)[i:i+5]))/cert['scale']/n
    if r['set']=='test':E.append(pred-(r['p2']['cost']-base))
assert len(E)==22 and len(seen)==107
assert abs(math.sqrt(sum(x*x for x in E)/22)-8.61458e-6)<1e-9
print('133 simulations, 107 flag classes in the strip family, 22 unseen test classes')
for chart,count in [('2_1',98),('4_1',62),('4_2',8)]:
    w=rows('wave_'+chart+'.jsonl');assert len(w)==len({tuple(t['q']) for t in w})==count
    for v in w:
        e=v['eigenvalues']
        assert v['residual']<1e-8 and v['flux']<1e-9 and len(e)==7 and all(math.isfinite(q) for q in e)
        assert e==sorted(e) and (e[0]>0 if any(v['q']) else max(map(abs,e[:3]))<1e-8)
        if 'dense' in v:assert abs(v['dense'][0]-e[0])<1e-7
    assert w[0]['eigenvalues'][3]>3.63
    print('spectrum',chart,len(w),'sampled points. Lowest nonzero sampled axis cost at',min(y['q'][0] for y in w if y['q'][0]>0 and not any(y['q'][1:])))
