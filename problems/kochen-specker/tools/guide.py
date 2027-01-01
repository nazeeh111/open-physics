"""Generate and verify the self-contained six-case proof and deletion tables."""
from pathlib import Path
from itertools import combinations
import json, sys
if not __debug__:raise SystemExit("Enable assertions.")
data=json.loads(Path('cert/upper.json').read_text())
V=dict(enumerate(data['rays'],1))
assert len(V)==31
def dot(i,j):return sum(a*b for a,b in zip(V[i],V[j]))
def vec(i):return '('+', '.join(map(str,V[i])).replace('-', '−')+')'
def num(L):return ', '.join(map(str,L))
def basis(B):return '('+num(B)+')'
def unpack(mask):
    assert type(mask)==int and 0<=mask<1<<31
    return [i for i in V if mask>>(i-1)&1]
for i,j in combinations(V,2):
    assert dot(i,i)*dot(j,j)>dot(i,j)**2
E=[(i,j) for i,j in combinations(V,2) if not dot(i,j)]
T=[list(t) for t in combinations(V,3) if all(dot(i,j)==0 for i,j in combinations(t,2))]
assert (len(E),len(T))==(71,17)
def blockers(i,S):return [a for a in S if not dot(a,i)]
def paths(node,S=(),history=()):
    mask,*children=node
    B=unpack(mask)
    assert B in T and not set(B).intersection(S)
    avail=[i for i in B if not blockers(i,S)]
    assert len(avail)==len(children)
    assert len(avail)==(3,2)[len(S)] if len(S)<2 else len(avail)<=1
    if not children:
        yield S,history+((B,0),)
    for i,c in zip(avail,children):
        yield from paths(c,S+(i,),history+((B,i),))
cases=list(paths(data['tree']))
assert [s[:2] for s,h in cases]==[(1,4),(1,5),(2,4),(2,5),(3,6),(3,9)]
paper=Path('UPPER.md').read_text()
for s,h in cases:
    assert f'|{num(s[:2])}|{num(s[2:])}|{basis(h[-1][0]).replace(" ","")}|' in paper
def diagram():
    out=['''<svg xmlns="http://www.w3.org/2000/svg" width="960" height="600" viewBox="0 0 960 600" role="img" aria-labelledby="ck-tree-title ck-tree-desc">
<title id="ck-tree-title">Six ways to start marking the 31 rays</title>
<desc id="ck-tree-desc">Mark ray 1, 2 or 3. After 1 or 2, choose 4 or 5. After 3, choose 6 or 9. Forced marks block every member of the final basis in each of the six cases.</desc>
<rect width="960" height="600" fill="#f5f5f5"/>''']
    ink,soft,accent,rule='#2d3142','#4f5d75','#ae3c19','#bfc0c0'
    def label(x,y,s,size=16,weight=500,colour=ink,mono=False,anchor='middle',serif=False):
        face='Georgia,serif' if serif else ('Menlo,Consolas,monospace' if mono else 'system-ui,sans-serif')
        out.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-family="{face}" font-size="{size}" font-weight="{weight}" fill="{colour}">{s}</text>')
    def line(d,c=soft,w=1):
        out.append(f'<path d="{d}" stroke="{c}" stroke-width="{w}" fill="none"/>')
    def box(x,y,w=176,face='#ffffff',stroke=ink):
        out.append(f'<rect x="{x-w//2}" y="{y}" width="{w}" height="52" rx="6" fill="{face}" stroke="{stroke}"/>')
    label(40,48,'Six ways to start',28,400,anchor='start',serif=True)
    label(920,44,'31 RAYS   /   17 BASES   /   71 PAIRS',12,500,soft,True,'end')
    line('M40 68H920',rule)
    line('M480 144V196 M180 196V178Q180 170 188 170H772Q780 170 780 178V196')
    for x in (180,480,780):line(f'M{x} 248V280')
    box(480,92,176,'#fce9df',accent)
    label(480,114,'Mark one ray',16,650,accent)
    label(480,133,'(1, 2, 3)',12,500,accent,True)
    for choice,x in enumerate((180,480,780),1):
        box(x,196)
        label(x,218,f'Mark {choice}',16,650)
        label(x,237,vec(choice),12,500,soft,True)
        group=cases[2*choice-2:2*choice]
        box(x,280)
        label(x,302,'Choose '+' or '.join(str(s[1]) for s,h in group),16,650)
        label(x,320,'in '+basis(group[0][1][1][0]),12,500,soft,True)
        line(f'M{x-128} 360h256 M{x-128} 400h256 M{x-128} 452h256 M{x-128} 504h256',rule)
        for a,t in ((x-104,'Pick'),(x-32,'Forced'),(x+72,'Blocked basis')):label(a,385,t,12,600,soft)
        for i,(s,h) in enumerate(group):
            y=432+52*i
            label(x-104,y,str(s[1]),16,650)
            label(x-32,y,str(len(s)-2),16,500,ink,True)
            label(x+72,y,basis(h[-1][0]),14,500,ink,True)
    line('M40 540H920',rule)
    label(40,572,'Each forced mark is the only choice left in its basis. The last basis has none.',16,500,soft,False,'start')
    return '\n'.join(out+['</svg>'])
def branches():
    for i,(s,h) in enumerate(cases):
        text=[f'<details name="branch"{" open" if not i else ""}><summary><span class="tag">{i+1:02}</span> Mark {s[0]} and {s[1]}<span class="aside">{len(s)-2} forced marks</span></summary>']
        text.append('<div class="branch"><p>Choose '+str(s[0])+' in (1, 2, 3). That rules out '+str(next(x for x in h[1][0] if not dot(s[0],x)))+' in '+basis(h[1][0])+'. Choose '+str(s[1])+' from the two rays left.</p><ol>')
        for j,(B,k) in enumerate(h[2:],2):
            z=[(a,blockers(a,s[:j])[0]) for a in B if a!=k]
            reasons=' and '.join(f'{b} rules out {a}' for a,b in z)
            text.append(f'<li><strong>{"Mark "+str(k) if k else "No choice"}</strong><span>In {basis(B)}, {reasons}.{" All three are blocked." if not k else ""}</span></li>')
        text.append('</ol></div></details>')
        yield '\n'.join(text)
def omissions():
    assert len(data['deletions'])==31
    for i,m in enumerate(data['deletions'],1):
        S=unpack(m);bases=[b for b in T if i not in b]
        assert i not in S and all(dot(a,b) for a,b in combinations(S,2))
        assert all(len(set(b).intersection(S))==1 for b in bases)
        # Some orthogonal pairs survive even when their third member is gone.
        pairs=sum(i not in e for e in E)
        yield f'<details name="omit"><summary><b>Remove {i}</b> <span class="coords">{vec(i)}</span></summary><p>Mark <strong>{num(S)}</strong> and leave every other remaining ray unmarked. This meets all {len(bases)} surviving bases and respects all {pairs} pairs.</p></details>'
def catalogue():
    for i in V:
        near=[j for j in V if not dot(i,j)]
        yield f'<tr><th scope="row">{i}</th><td>{vec(i)}</td><td>{num(near)}</td></tr>'
def build():
    template=Path('guide/template.txt').read_text()
    svg=diagram()
    page=template.replace('~diagram~',svg).replace('~branches~','\n'.join(branches())).replace('~omit~','\n'.join(omissions())).replace('~list~','\n'.join(catalogue()))
    assert '~' not in page
    for name,text in [('guide/choices.svg',svg+'\n'),('guide/index.html',page)]:
        if sys.argv[1:]==['--build']:Path(name).write_text(text)
        else:assert len(sys.argv)==1 and Path(name).read_text()==text
    print('Verified 31 distinct directions, 71 perpendicular pairs, 17 bases, six branches, 31 deletion colourings and both rendered files.')
if __name__=='__main__':build()
