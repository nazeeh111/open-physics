"""Exact flux checks on a finite subgroup of SU(4).

(k,p,q) represents exp(pi i k/4) X^p Z^q for a clock and a shift
with Z X = i X Z. The kernel in the quotient adds 4 to k.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product, combinations
from random import Random
import json

def check(test,msg):
    if not test: raise ArithmeticError(msg)

def mul(x,y):
    a,b,c=x
    d,e,f=y
    return (a+d+2*c*e)%8,(b+e)%4,(c+f)%4

def inv(x):
    a,b,c=x
    return (-a+2*b*c)%8,(-b)%4,(-c)%4

one=(0,0,0)
h=(4,0,0)
clock=(1,0,1)
shift=(1,1,0)
group=[x for x in product(range(8),range(4),range(4)) if sum(x)%2==0]

def add(x,i,a=1):
    v=list(x)
    v[i]=(v[i]+a)%M
    return tuple(v)

def reflect(x):
    return ((1-x[0])%M,*x[1:])

def plaquette(edge,x,i,j):
    return mul(mul(edge(x,i),edge(add(x,i),j)),inv(mul(edge(x,j),edge(add(x,j),i))))

def twist(x,i,j):
    return int(i==0 and j==1 and x[0]==x[1]==0)

def flat(x,i):
    if i==0 and x[0]==0:return shift
    if i==1 and x[1]==0:return clock
    return one

# Cochains over F_2 are sets of faces. Symmetric difference is addition.
def flip(S,key):
    if key in S: S.remove(key)
    else: S.add(key)

def boundary(chain):
    out=set()
    for x,axes in chain:
        for i in axes:
            rest=tuple(a for a in axes if a!=i)
            flip(out,(x,rest))
            flip(out,(add(x,i),rest))
    return out

def cob(face):
    out=set()
    for x,axes in face:
        for i in directions:
            if i in axes: continue
            full=tuple(sorted((*axes,i)))
            flip(out,(x,full))
            flip(out,(add(x,i,-1),full))
    return out

def dual(cell):
    x,axes=cell
    comp=tuple(i for i in directions if i not in axes)
    for i in comp: x=add(x,i,-1)
    return x,comp

def primal(cell):
    x,axes=cell
    for i in axes:x=add(x,i)
    return x,tuple(i for i in directions if i not in axes)

def clusters(edges):
    adjacency=defaultdict(set)
    for e in edges:
        x,(i,)=e
        adjacency[x].add(e)
        adjacency[add(x,i)].add(e)
    rest=set(edges)
    while rest:
        stack=[next(iter(rest))]
        comp=set()
        while stack:
            e=stack.pop()
            if e not in rest: continue
            rest.remove(e);comp.add(e)
            x,(i,)=e
            for v in [x,add(x,i)]:stack.extend(adjacency[v]&rest)
        check(not boundary(comp),"cycle component not closed")
        yield comp

def fill(edges,order):
    """Successive cubical projections. Integer labels are unwrapped locally."""
    start=next(iter(edges))[0]
    vertices=set()
    for x,(i,) in edges:vertices.update((x,add(x,i)))
    arcs=[]
    for axis in directions:
        vals=[(x[axis]-start[axis]+M//2)%M-M//2 for x in vertices]
        low,high=min(vals),max(vals)
        check(high-low<M//2,"winding component incorrectly accepted")
        arcs.append([(start[axis]+k)%M for k in range(low,high+1)])
    result=set()
    for axis in order:
        for layer in reversed(arcs[axis][1:]):
            work=[(x,i) for x,(i,) in edges if x[axis]==layer and i!=axis]
            for x,i in work:
                face=(add(x,axis,-1),tuple(sorted((axis,i))))
                flip(result,face)
                edges=edges^boundary({face})
    check(not edges,"nonzero residue")
    return result

M=8
directions=range(4)
vertices=list(product(range(M),repeat=4))
faces=list(combinations(directions,2))
def test_magnetic():
    rng=Random(12091)
    for g in group:
        check(mul(g,inv(g))==one==mul(inv(g),g),"inverse")
        check(mul(g,h)==mul(h,g),"central kernel")
    for i,j in faces:
        check(plaquette(flat,(0,0,0,0),i,j)==((6,0,0) if not i and j==1 else one),
              "wrong clock-shift commutator")
    counts=defaultdict(int)
    for sample in range(8):
        base=tuple(rng.randrange(M) for _ in directions)
        if sample in (1,2,3):base=(0,0,M-1,0)
        gauge={x:rng.choice(group) for x in vertices}
        lift={(x,i):rng.choice((h,one)) for x in vertices for i in directions}
        def perturbed(x,i):
            val=flat(x,i)
            if sample>0 and x==base and i==0:
                val=mul(val,(0,2,0))
            if sample>3 and x==add(base,1,-1) and i==1:
                val=mul(val,(0,0,2))
            return val
        edges={(x,i):mul(lift[x,i],mul(mul(gauge[x],perturbed(x,i)),inv(gauge[add(x,i)])))
               for x in vertices for i in directions}
        def direct(x,i):return edges[x,i]
        def mirrored(x,i):
            v=reflect(x)
            return inv(edges[add(v,i,-1),i]) if i==0 else edges[v,i]
        for flag,edge in enumerate((direct,mirrored)):
            K={}
            bad=set()
            for x in vertices:
                for i,j in faces:
                    y=plaquette(edge,x,i,j)
                    p=(x,(i,j))
                    b=twist(x,i,j)
                    if y[1:]==(0,0) and y[0]%4==2*b:
                        K[p]=y[0]//2
                    else:
                        bad.add(p);K[p]=b
            a={p for p,k in K.items() if ((k-twist(p[0],*p[1]))%4)//2}
            current=cob(a)
            check(not cob(current),"coboundary not closed")
            dual_edges=set(map(dual,current))
            check(not boundary(dual_edges),"dual graph is not a cycle")
            if current: counts["nonzero_currents"]+=1
            def flux(correction):
                out=defaultdict(int)
                for (x,I),val in K.items():
                    if I==(0,1):out[x[2:]]+=val-2*((x,I) in correction)
                return {a%4 for a in out.values()}
            expected={1 if flag else 3}
            if flux(set())!=expected:counts["raw_failures"]+=1
            for order in (tuple(directions),tuple(reversed(directions)),(1,3,0,2)):
                repair=set()
                for comp in clusters(dual_edges):
                    chain=fill(comp,order)
                    check(boundary(chain)==comp,"failed filling")
                    repair^=set(map(primal,chain))
                check(cob(repair)==current,"lift not closed")
                check(flux(repair)==expected,"wrong flux or reflection sign")
                counts["plane_sums_checked"]+=M*M
                counts["fillings_checked"]+=1
    check(counts["raw_failures"]>0 and counts["nonzero_currents"]>0,"no adverse case")
    loop={((i,0,0,0),(0,)) for i in range(M)}
    check(not boundary(loop),"winding test invalid")
    try: fill(loop,tuple(directions))
    except ArithmeticError as e: check("winding" in str(e),"unexpected failure")
    else: raise ArithmeticError("failed to reject winding loop")
    return dict(counts, rejected_winding=True)

def tile_test():
    """Test duplication of an entire marked row, for even tile counts."""
    ntested=0
    for n in range(2,16,2):
        for mask in range(1,2**n):
            row=[(mask>>i)&1 for i in range(n)]
            start=row.index(1)
            width=1
            while width<n:
                cut=start+min(width,n//2)
                old=row.copy()
                for j in range(n//2): row[(cut+j)%n]=old[(cut-1-j)%n]
                width=min(width*2,n)
                check(all(row[(start+j)%n] for j in range(width)),"failed reflection growth")
            ntested+=1
    return ntested

def diagonal_counterexample():
    # Pin all exterior links except one possible diagonal link to identity.
    # In the four outgoing links at zero the weight is 2 per positive plaquette.
    origin=(0,0,0,0)
    diag=add(add(origin,0),1,-1)
    incident=set()
    for i,j in faces:
        for x in (origin,add(origin,i,-1),add(origin,j,-1)):incident.add((x,i,j))
    out=[]
    for marker in (1,-1):
        total=high=0
        for signs in product((1,-1),repeat=4):
            def f(x,i):
                if x==origin:return signs[i]
                if x==diag and i==1:return marker
                return 1
            count=sum(f(x,i)*f(add(x,i),j)*f(add(x,j),i)*f(x,j)==1 for x,i,j in incident)
            total+=2**count
            if signs[0]==1: high+=2**count
        out.append(Q(high,total))
    check(out==[Q(275264,280384),Q(137632,147872)],"diagonal collar negative control")
    return list(map(str,out))

if __name__=="__main__":
    print(json.dumps({"SU4_lift_group_size":len(group),"M":M,
        "magnetic":test_magnetic(),"even_tile_patterns":tile_test(),
        "face_collar_counterexample":diagonal_counterexample()},indent=2,sort_keys=True))
