"""Integer verification of the number and cost of the exceptional sites on x=L/2.

A base-four transducer reads y,z least significant digit first. The last
x digit is two. Previous digits of x vanish. The value -1 stores a resolved
color zero, -2 stores a resolved one, and a nonnegative value stores a carry.
"""
from pathlib import Path
from itertools import product
import json
from selector import forms,inputs,AXES,ORDER,add
ROOT=Path(__file__).resolve().parents[1]
FORMS=tuple(forms())
ROW={u:i for i,u in enumerate(FORMS)}
DIG=tuple(product(range(4),repeat=2))
START=((0,)*len(FORMS),True,True)
def step(state,y,z,top=False):
    carry,my,mz=state
    def digit(k,u):
        if k<0:return k
        v=k+u[1]*y+u[2]*z+2*u[0]*top
        if v%4==0 and not top:return v//4
        return -2 if v%4==2 else -1
    return (tuple(digit(k,u) for k,u in zip(carry,FORMS,strict=True)),
            my and y==0,mz and z==0)
def cost(t,odd):
    bits,my,mz=t
    assert max(bits)<0 and bits[ROW[AXES[0]]]==-2
    B={u:int(bits[i]==-2) for i,u in enumerate(FORMS)}
    B[AXES[0]]=0
    mark=(False,my,mz)
    bad=0
    def compare(a,b):
        nonlocal bad
        x,y,s,d,e=(B[v] for v in inputs(a,b))
        if x!=y:return -1 if x==s else 1
        if d!=x and e!=y:bad+=1;return 0
        return int(e!=y)-int(d!=x)
    for u in FORMS:
        if u in AXES:continue
        for i in ((i for i in range(3) if u[i]==1) if sum(u)==2 else (u.index(1),)):
            if all(mark[j] for j in range(3) if u[j] and i!=j):
                bad+=B[u]!=B[AXES[i]]
    cmp={(a,b):compare(AXES[a],AXES[b]) for a,b,k in ORDER}
    for i,j,k in ORDER:
        a,b,c=AXES[i],AXES[j],AXES[k]
        if mark[j] and not mark[i]:bad+=B[add(b,a,2)]==B[a]
        ab,bc,ac=cmp[i,j],cmp[j,k],cmp[i,k]
        bad+=int(ab>0 and odd[i])
        bad+=int(ab>=0 and bc>=0 and ac<0)
        sc=compare(add(a,b),c)
        for cut in [0,1]:bad+=sum(v>=cut for v in [ac,bc,sc])==2
        dc=compare(add(a,b,2),c)
        if bc>=0:bad+=ac!=dc
        if ac>0:
            bad+=(dc>0)!=(bc>=0)
            if dc==0:bad+=B[b]==B[c]
        match=all(B[a]==B[add(a,b,k)] for k in (4,8,12))
        opp=B[a]!=B[add(a,b,2)]
        if ab<=0:bad+=not match or opp
        if not mark[i] and match and opp:bad+=B[a]==B[b]
    return bad

def main():
    # L=4^n >= 16. The first lower digit also supplies the parity bits.
    nodes={};out=[];edges=[];states=[]
    def ix(s):
        if s not in nodes:nodes[s]=len(nodes);states.append(s)
        return nodes[s]
    initial=[ix((step(START,y,z),(False,bool(y&1),bool(z&1)))) for y,z in DIG]
    for state,odd in states:
        edges.append([ix((step(state,y,z),odd)) for y,z in DIG])
        costs=[cost(step(state,y,z,True),odd) for y,z in DIG]
        out.append((sum(v!=0 for v in costs),sum(costs)))
    # Every integer recurrence below is checked on every reachable state.
    def apply(v):return [tuple(sum(v[k][j] for k in row) for j in (0,1)) for row in edges]
    vectors=[out];totals=[]
    for k in range(8):
        v=vectors[-1];n=k+2;L=4**n
        actual=[sum(v[x][j] for x in initial) for j in (0,1)]
        print(k,len(nodes),actual,flush=True)
        assert actual==[24*L-144,34*L+120]
        totals.append([L,*actual])
        if k>=2:
            rec=[(v[x][j]-5*vectors[-2][x][j]+4*vectors[-3][x][j])
                 for x in range(len(nodes)) for j in (0,1)]
            print('recurrence nonzeros',sum(r!=0 for r in rec),flush=True)
            if not any(rec):break
        vectors.append(apply(v))
    assert k<7 and not any(rec)
    answer=dict(states=len(states),edges=len(states)*16,terminal=len(states)*16,
                first_vector_recurrence=k-2,initial=totals,
                formulas=['24*L-144','34*L+120'])
    (ROOT/'runs'/'pins.json').write_text(json.dumps(answer,indent=2)+'\n')
if __name__=='__main__':main()
